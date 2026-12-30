#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Shortcut Panel – kolorowe kafelki w stylu Windows 8 (PySide6, ciemny motyw).

Wymagania:  pip install PySide6
Uruchomienie:  python shortcut_panel.py

Kafelek działa w 2 trybach:
  * pojedynczy – kliknięcie od razu otwiera skrót (folder / plik / program),
  * lista      – kliknięcie rozwija menu z wybranymi skrótami.

Skróty można dodać:
  * ręcznie (plik / folder),
  * importem skrótów Windows (.lnk), Linux/Kubuntu (.desktop) oraz internetowych (.url),
    pojedynczo, wielu naraz, z całego folderu albo przeciągając pliki do okna edycji.

Dane zapisują się w pliku tiles.json (ścieżka widoczna w Ustawieniach ⚙).
"""
import configparser
import copy
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import uuid
from pathlib import Path

from functools import lru_cache

from PySide6.QtCore import (QByteArray, QCoreApplication, QMimeData, QEvent, QFileInfo, QPoint, QPointF, QRect, QRectF, QSize,
                            QStandardPaths, Qt, QTimer, QUrl, Signal)
from PySide6.QtGui import (QColor, QCursor, QDesktopServices, QFont, QGuiApplication,
                           QFontDatabase, QFontMetrics, QIcon, QKeySequence, QLinearGradient, QPainter, QPalette, QPen,
                           QPixmap, QShortcut, QTextOption,
                           QActionGroup, QDrag, QPainterPath)
from PySide6.QtSvg import QSvgRenderer
from PySide6.QtCore import QEvent, QObject
from PySide6.QtWidgets import QAbstractButton, QAbstractItemView, QAbstractSpinBox, QSlider
from PySide6.QtWidgets import (QApplication, QButtonGroup, QCheckBox, QCompleter, QColorDialog, QComboBox, QDialog,
                               QDialogButtonBox, QFileDialog, QFileIconProvider,
                               QFrame, QGridLayout, QHBoxLayout, QInputDialog,
                               QLabel, QLineEdit, QListWidget, QListWidgetItem,
                               QMainWindow, QMenu, QPlainTextEdit, QStyle, QStyledItemDelegate, QStyleOptionViewItem, QMessageBox, QPushButton,
                               QRadioButton, QScrollArea, QSlider, QSpinBox, QStackedWidget, QTabBar, QTabWidget,
                               QVBoxLayout, QWidget, QWidgetAction)

APP_NAME = "ShortcutPanel"
OLD_APP_NAME = "TileLauncher"  # stary folder danych (migracja)
IS_WIN = os.name == "nt"
SHORTCUT_EXT = {".lnk", ".desktop", ".url"}

# Rozmiary kafelków jak w Windows 8 (w komórkach siatki: szerokość x wysokość).
# Small = 1x1, średni = 2x2, szeroki = 4x2, duży = 4x4.
SPACING = 12
SIZE_LABELS = [("small", "Small"), ("medium", "Medium"), ("wide", "Wide"), ("large", "Large")]
SIZE_SPANS = {"small": (1, 1), "medium": (2, 2), "wide": (4, 2), "large": (4, 4)}

# Układ własnej ikony kafelka
ICON_MODES = [("fit", "Fit (with chosen size)"),
              ("fill", "Fill the whole tile (crop)"),
              ("stretch", "Stretch over the whole tile")]
ALIGN_GRID = [["tl", "t", "tr"], ["l", "c", "r"], ["bl", "b", "br"]]
ALIGN_ARROWS = {"tl": "↖", "t": "↑", "tr": "↗", "l": "←", "c": "●", "r": "→",
                "bl": "↙", "b": "↓", "br": "↘"}
LIST_MAX = 24  # largest font size of the shortcut list
NAME_MIN, NAME_MAX = 7, 32  # tile name font size in points; 0 = auto (10.5)
ALIGN_ALL = {"auto"} | {a for row in ALIGN_GRID for a in row}


# Wbudowane ikony folderów (SVG) – można je dowolnie kolorować
DEFAULT_FOLDER_COLOR = "#F7C948"
BUILTIN_ICONS = [("folder", "Folder"), ("open", "Open folder"), ("star", "With star"),
                 ("gear", "With gear"), ("image", "With picture"), ("heart", "With heart"),
                 ("document", "Documents"), ("download", "Downloads"), ("game", "Games"),
                 ("headphones", "Headphones"), ("speaker", "Speaker"), ("film", "Film")]
BUILTIN_IDS = {i for i, _ in BUILTIN_ICONS}


# own tile sizes in pixels: settings key -> (label, minimum, maximum); 0 = derived from Medium
CUSTOM_SIZES = {"small_size": ("Small", 40, 200), "wide_w": ("Wide – width", 100, 640),
                "wide_h": ("Wide – height", 60, 320), "large_size": ("Large", 150, 640)}


def custom_size(settings: dict, key: str) -> int:
    try:
        v = int(settings.get(key, 0))
    except (TypeError, ValueError):
        return 0
    _, lo, hi = CUSTOM_SIZES[key]
    return max(lo, min(hi, v)) if v > 0 else 0


def medium_size(settings: dict) -> int:
    """Side of the Medium tile; 0 or a broken value in the settings means Auto (160 px)."""
    try:
        v = int(settings.get("tile_size", 0))
    except (TypeError, ValueError):
        return 160
    return v if v > 0 else 160


def tile_dims(size_key, sizes):
    """Width and height of a tile; `sizes` is the settings dict (or just the Medium size)."""
    if not isinstance(sizes, dict):
        sizes = {"tile_size": sizes}
    cell = max(40, (medium_size(sizes) - SPACING) // 2)
    cw, ch = SIZE_SPANS.get(size_key, (2, 2))
    w, h = cw * cell + (cw - 1) * SPACING, ch * cell + (ch - 1) * SPACING
    if size_key in ("small", "large"):
        side = custom_size(sizes, f"{size_key}_size")
        return (side, side) if side else (w, h)
    if size_key == "wide":
        return custom_size(sizes, "wide_w") or w, custom_size(sizes, "wide_h") or h
    return w, h


# Paleta w stylu Windows 8
PALETTE = [
    ("Violet", "#A200FF"), ("Magenta", "#FF0097"), ("Teal", "#00ABA9"),
    ("Lime", "#8CBF26"), ("Brown", "#A05000"), ("Pink", "#E671B8"),
    ("Orange", "#F09609"), ("Blue", "#1BA1E2"), ("Red", "#E51400"),
    ("Green", "#339933"), ("Indigo", "#6A00FF"), ("Steel", "#647687"),
]

TILE_MIME = "application/x-shortcutpanel-tile"
RADIUS = 14
SORT_MODES = [("custom", "Custom (drag with mouse)"), ("az", "Name A–Z"), ("za", "Name Z–A"),
              ("color", "Color"), ("size", "Size (largest first)"), ("count", "Most shortcuts")]
SORT_KEYS = {"az": lambda t: t["name"].casefold(), "za": lambda t: t["name"].casefold(),
             "color": lambda t: QColor(t["color"]).hsvHue(),
             "size": lambda t: -SIZE_SPANS[t["size"]][0] * SIZE_SPANS[t["size"]][1],
             "count": lambda t: -len(t["items"])}

STYLE = """
* { font-family: "Segoe UI Variable", "Segoe UI", "Noto Sans", sans-serif; }
QPushButton, QLineEdit, QSpinBox, QComboBox { background: #23262f; color: #eceef4;
    border: 1px solid #333846; border-radius: 8px; padding: 6px 12px; }
QPushButton:hover, QComboBox:hover { background: #2c303c; border-color: #48506a; }
QPushButton:pressed, QPushButton:checked { background: #5b6cff; }
QPushButton:disabled { color: #666b78; }
QPlainTextEdit { background: #23262f; color: #eceef4; border: 1px solid #333846;
    border-radius: 10px; padding: 8px; font-size: 11pt; selection-background-color: #5b6cff; }
QLineEdit:focus, QSpinBox:focus, QPlainTextEdit:focus { border-color: #6d7cff; }
QListWidget { background: #1a1c23; border: 1px solid #2c303c; border-radius: 10px; padding: 4px; outline: 0; }
QListWidget::item:focus { border: none; outline: none; }
QListWidget::item { padding: 6px; border-radius: 6px; }
QListWidget::item:selected { background: #323a6b; color: white; }
QMenu { background: #1f222a; border: 1px solid #333846; padding: 6px; }
QMenu::item { padding: 7px 26px 7px 30px; border-radius: 6px; color: #eceef4; }
QMenu::item:selected { background: #343a50; }
QMenu::item:disabled { color: #666b78; }
QMenu::separator { height: 1px; background: #333846; margin: 4px 6px; }
QScrollBar:vertical { background: transparent; width: 10px; }
QScrollBar:horizontal { background: transparent; height: 10px; }
QScrollBar::handle { background: #3b4050; border-radius: 4px; min-height: 30px; min-width: 30px; }
QScrollBar::add-line, QScrollBar::sub-line { width: 0; height: 0; }
QScrollBar::add-page, QScrollBar::sub-page { background: none; }
QToolTip { background: #23262f; color: #eceef4; border: 1px solid #333846; padding: 5px; }
"""


DROPDOWN_STYLE = """
QComboBox { min-width: 150px; padding: 6px 34px 6px 12px; combobox-popup: 0; }
QComboBox::drop-down { subcontrol-origin: padding; subcontrol-position: center right;
    width: 30px; border: none; background: transparent; }
QComboBox::down-arrow { image: url(@ARROW@); width: 12px; height: 8px; }
QComboBox QAbstractItemView { background: #1f222a; color: #eceef4; border: 1px solid #333846;
    padding: 4px; outline: 0; selection-background-color: #343a50; }
QComboBox QAbstractItemView::item { min-height: 30px; padding: 0 8px; border-radius: 6px; }
QComboBox QAbstractItemView::item:hover, QComboBox QAbstractItemView::item:selected {
    background: #3a4266; color: white; }
QMenu::indicator { width: 14px; height: 14px; left: 10px; }
QRadioButton { spacing: 8px; }
QRadioButton::indicator { width: 14px; height: 14px; border: 1px solid #5a6178; border-radius: 8px;
    background: #23262f; }
QRadioButton::indicator:checked { width: 6px; height: 6px; border: 5px solid #5b6cff; background: white; }
QMenu::indicator:checked { image: url(@CHECK@); }
QCheckBox { spacing: 8px; }
QCheckBox::indicator { width: 14px; height: 14px; border: 1px solid #5a6178; border-radius: 4px;
    background: #23262f; }
QCheckBox::indicator:checked { image: url(@CHECK@); background: #5b6cff; border-color: #5b6cff; }
QSpinBox { padding: 6px 34px 6px 12px; min-width: 56px; }
QSpinBox::up-button, QSpinBox::down-button { subcontrol-origin: border; width: 28px;
    background: transparent; border: none; border-left: 1px solid #333846; }
QSpinBox::up-button { subcontrol-position: top right; border-top-right-radius: 8px;
    border-bottom: 1px solid #333846; }
QSpinBox::down-button { subcontrol-position: bottom right; border-bottom-right-radius: 8px; }
QSpinBox::up-button:hover, QSpinBox::down-button:hover { background: #343a50; }
QSpinBox::up-button:pressed, QSpinBox::down-button:pressed { background: #5b6cff; }
QSpinBox::up-arrow { image: url(@UP@); width: 10px; height: 7px; }
QSpinBox::down-arrow { image: url(@ARROW@); width: 10px; height: 7px; }
QPushButton[dropdown="true"] { padding-right: 34px; }
QPushButton::menu-indicator { image: url(@ARROW@); width: 12px; height: 8px;
    subcontrol-origin: border; subcontrol-position: center right; right: 12px; }
"""


def svg_file(name: str, size: str, path: str, color: str) -> str:
    """Writes a small line icon as SVG (sharp at any screen scale) for use in style sheets."""
    w, h = size.split()
    f = Path(tempfile.gettempdir()) / f"shortcutpanel_{name}.svg"
    f.write_text(f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {size}">'
                 f'<path d="{path}" fill="none" stroke="{color}" stroke-width="2" '
                 f'stroke-linecap="round" stroke-linejoin="round"/></svg>', encoding="utf-8")
    return f'"{f.as_posix()}"'


class HandCursor(QObject):
    """Application-wide filter: pointing hand over everything that can be clicked."""

    @staticmethod
    def _set(widget, on):
        if on:
            widget.setCursor(Qt.PointingHandCursor)
        else:
            widget.unsetCursor()

    def eventFilter(self, obj, e):
        kind = e.type()
        if kind in (QEvent.Polish, QEvent.EnabledChange):
            if isinstance(obj, (QAbstractButton, QComboBox, QAbstractSpinBox, QSlider)):
                self._set(obj, obj.isEnabled())  # text fields inside keep the I-beam
            elif kind == QEvent.Polish and isinstance(obj, QAbstractItemView):
                obj.viewport().setMouseTracking(True)
            elif kind == QEvent.Polish and isinstance(obj, QTabBar):
                obj.setMouseTracking(True)
        elif kind == QEvent.MouseMove:  # only over an entry, not over empty space
            if isinstance(obj, QMenu):
                a = obj.actionAt(e.position().toPoint())
                self._set(obj, bool(a and a.isEnabled() and not a.isSeparator()))
            elif isinstance(obj, QTabBar):
                i = obj.tabAt(e.position().toPoint())
                self._set(obj, i >= 0 and obj.isTabEnabled(i))
            elif isinstance(obj.parent(), QAbstractItemView) and obj is obj.parent().viewport():
                index = obj.parent().indexAt(e.position().toPoint())
                self._set(obj, index.isValid() and bool(index.flags() & Qt.ItemIsEnabled))
        return False


def apply_dark_theme(app: QApplication):
    app.setStyle("Fusion")
    pal = QPalette()
    pal.setColor(QPalette.Window, QColor(19, 20, 26))
    pal.setColor(QPalette.WindowText, QColor(241, 241, 241))
    pal.setColor(QPalette.Base, QColor(26, 28, 35))
    pal.setColor(QPalette.AlternateBase, QColor(35, 38, 47))
    pal.setColor(QPalette.Text, QColor(241, 241, 241))
    pal.setColor(QPalette.Button, QColor(35, 38, 47))
    pal.setColor(QPalette.ButtonText, QColor(241, 241, 241))
    pal.setColor(QPalette.ToolTipBase, QColor(35, 38, 47))
    pal.setColor(QPalette.ToolTipText, QColor(241, 241, 241))
    pal.setColor(QPalette.Highlight, QColor(91, 108, 255))
    pal.setColor(QPalette.HighlightedText, QColor(255, 255, 255))
    pal.setColor(QPalette.PlaceholderText, QColor(130, 130, 130))
    pal.setColor(QPalette.Link, QColor(80, 160, 255))
    for role in (QPalette.WindowText, QPalette.Text, QPalette.ButtonText):
        pal.setColor(QPalette.Disabled, role, QColor(120, 120, 120))
    app.setPalette(pal)
    app.setStyleSheet(STYLE + DROPDOWN_STYLE
                      .replace("@ARROW@", svg_file("chevron", "12 8", "M2 2L6 6L10 2", "#aeb4c6"))
                      .replace("@UP@", svg_file("chevron_up", "12 8", "M2 6L6 2L10 6", "#aeb4c6"))
                      .replace("@CHECK@", svg_file("check", "14 14", "M3 7.5L6 10.5L11 4", "#ffffff")))


# --------------------------------------------------------------------------- #
#  Model danych
# --------------------------------------------------------------------------- #

def new_id() -> str:
    return uuid.uuid4().hex[:12]


def make_item(name, target="", args="", command="", cwd="", origin="", icon="", image="",
              builtin="", tint=""):
    """Pojedynczy skrót wewnątrz kafelka.
    icon  = nazwa ikony z motywu systemu (.desktop), image = własny plik PNG/SVG (folder icons)."""
    return {"name": name, "target": target, "args": args, "command": command,
            "cwd": cwd, "origin": origin, "icon": icon, "image": image,
            "builtin": builtin, "tint": tint}


TAB_ICON_MIN, TAB_ICON_MAX = 16, 52   # icon size on the rail, px (0 = 28)
TAB_TEXT_MIN, TAB_TEXT_MAX = 6, 14    # caption size, pt (0 = 8)


def make_tab(name="New tab", builtin="folder", tint=""):
    """Zakładka (strona) z własnym zestawem kafelków; klucze ikony jak w skrócie (builtin/image/tint)."""
    return {"id": new_id(), "name": name, "builtin": builtin, "image": "", "tint": tint,
            "icon_size": 0, "icon_align": "c", "show_name": True,
            "name_color": "", "name_font": "", "name_size": 0, "name_align": "c"}


def normalize_tab(t: dict) -> dict:
    base = make_tab()
    base.update({k: v for k, v in t.items() if k in base})
    base["id"] = str(base["id"]) or new_id()
    base["name"] = str(base["name"]).strip() or "Tab"
    if base["builtin"] not in BUILTIN_IDS:
        base["builtin"] = ""
    if not isinstance(base["image"], str):
        base["image"] = ""
    for key in ("tint", "name_color"):  # empty = automatic
        if not isinstance(base[key], str) or (base[key] and not QColor(base[key]).isValid()):
            base[key] = ""
    for key, lo, hi in (("icon_size", TAB_ICON_MIN, TAB_ICON_MAX), ("name_size", TAB_TEXT_MIN, TAB_TEXT_MAX)):
        try:
            v = int(base[key])
            base[key] = max(lo, min(hi, v)) if v else 0
        except (TypeError, ValueError):
            base[key] = 0
    for key in ("icon_align", "name_align"):
        if base[key] not in ("l", "c", "r"):
            base[key] = "c"
    base["show_name"] = bool(base["show_name"])
    if not isinstance(base["name_font"], str):
        base["name_font"] = ""
    return base


def ensure_tabs(data: dict):
    """Zawsze istnieje co najmniej jedna zakładka; kafelki bez (lub z nieznaną) zakładką trafiają do pierwszej."""
    seen, tabs = set(), []
    for t in data.get("tabs") or []:
        if t["id"] not in seen:
            seen.add(t["id"])
            tabs.append(t)
    if not tabs:
        tabs = [make_tab("Main")]
    data["tabs"] = tabs
    ids = {t["id"] for t in tabs}
    for t in data["tiles"]:
        if t.get("tab") not in ids:
            t["tab"] = tabs[0]["id"]
    if data["settings"].get("tab") not in ids:
        data["settings"]["tab"] = tabs[0]["id"]


def make_tile(name="New tile", color=None, mode="single", tab=""):
    return {"id": new_id(), "name": name, "tab": tab,
            "color": color or random.choice(PALETTE)[1],
            "mode": mode, "icon": "", "size": "medium",
            "icon_mode": "fit", "icon_scale": 0, "icon_align": "auto", "show_name": True,
            "list_color": "", "list_bg": "", "list_text": "", "list_hover_text": "", "name_color": "", "name_align": "auto", "name_size": 0, "name_font": "",
            "icon_tint": "", "icon_builtin": "", "list_font": "", "list_size": 0, "show_path": False, "full_path": False, "items": []}


def normalize_tile(t: dict) -> dict:
    base = make_tile()
    base.update({k: v for k, v in t.items() if k in base})
    if base["mode"] not in ("single", "list"):
        base["mode"] = "single"
    if not isinstance(base["tab"], str):
        base["tab"] = ""
    if base["icon_mode"] not in {m for m, _ in ICON_MODES}:
        base["icon_mode"] = "fit"
    try:
        base["icon_scale"] = max(0, min(100, int(base["icon_scale"])))
    except (TypeError, ValueError):
        base["icon_scale"] = 0
    if base["icon_align"] not in ALIGN_ALL:
        base["icon_align"] = "auto"
    base["show_name"] = bool(base["show_name"])
    if not isinstance(base["name_font"], str):  # "" = default font
        base["name_font"] = ""
    # older files stored left / center / right (always at the bottom)
    base["name_align"] = {"left": "bl", "center": "b", "right": "br"}.get(base["name_align"], base["name_align"])
    if base["name_align"] not in ALIGN_ALL:
        base["name_align"] = "auto"
    try:
        size = int(base["name_size"])
        base["name_size"] = max(NAME_MIN, min(NAME_MAX, size)) if size else 0
    except (TypeError, ValueError):
        base["name_size"] = 0
    base["show_path"] = bool(base["show_path"])
    if not isinstance(base["list_font"], str):
        base["list_font"] = ""
    try:
        size = int(base["list_size"])
        base["list_size"] = max(NAME_MIN, min(LIST_MAX, size)) if size else 0
    except (TypeError, ValueError):
        base["list_size"] = 0
    base["full_path"] = bool(base["full_path"])
    for key in ("list_color", "list_bg", "list_text", "list_hover_text", "name_color", "icon_tint"):  # puste = auto
        if not isinstance(base[key], str) or (base[key] and not QColor(base[key]).isValid()):
            base[key] = ""
    if base["size"] not in SIZE_SPANS:
        base["size"] = "medium"
    if not isinstance(base["icon"], str):
        base["icon"] = ""
    if not isinstance(base["icon_builtin"], str) or base["icon_builtin"] not in BUILTIN_IDS:
        base["icon_builtin"] = ""
    if not QColor(str(base["color"])).isValid():
        base["color"] = "#1BA1E2"
    items = base["items"] if isinstance(base["items"], list) else []
    base["items"] = [{**make_item(""), **i} for i in items if isinstance(i, dict)]
    return base


def default_data():
    tab = make_tab("Main")
    return {"version": 1, "settings": {"tile_size": 160, "tab": tab["id"]}, "tiles": [], "tabs": [tab]}


class Store:
    """Odczyt / zapis pliku JSON."""

    def __init__(self, path: Path):
        self.path = path
        self.data = default_data()
        self.backup = None  # ścieżka kopii, gdy plik był uszkodzony
        if path.exists():
            try:
                self.load()
            except Exception:
                try:
                    bak = path.with_name(path.stem + ".corrupted.json")
                    shutil.copy2(path, bak)
                    self.backup = bak
                except Exception:
                    pass
                self.data = default_data()
        self.save()

    @property
    def settings(self) -> dict:
        return self.data["settings"]

    @property
    def tiles(self) -> list:
        return self.data["tiles"]

    @property
    def tabs(self) -> list:
        return self.data["tabs"]

    def tab(self, tid):
        return next((t for t in self.tabs if t["id"] == tid), None)

    def tile(self, tid):
        return next((t for t in self.tiles if t["id"] == tid), None)

    def index(self, tid):
        return next((i for i, t in enumerate(self.tiles) if t["id"] == tid), -1)

    @staticmethod
    def parse(path: Path) -> dict:
        """Czyta i waliduje plik JSON; przy błędzie rzuca wyjątek."""
        raw = json.loads(Path(path).read_text(encoding="utf-8-sig"))
        if not isinstance(raw, dict):
            raise ValueError("The JSON root must be an object {}.")
        data = default_data()
        if isinstance(raw.get("settings"), dict):
            data["settings"].update(raw["settings"])
        tiles = raw.get("tiles", [])
        if not isinstance(tiles, list):
            raise ValueError("The 'tiles' field must be a list.")
        data["tiles"] = [normalize_tile(t) for t in tiles if isinstance(t, dict)]
        raw_tabs = raw.get("tabs")
        data["tabs"] = [normalize_tab(t) for t in raw_tabs if isinstance(t, dict)] \
            if isinstance(raw_tabs, list) else []
        ensure_tabs(data)
        return data

    def load(self):
        """Wczytuje plik; przy błędzie rzuca wyjątek i nie zmienia danych w pamięci."""
        self.data = self.parse(self.path)

    def save(self):
        self.path.parent.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.data, ensure_ascii=False, indent=2),
                       encoding="utf-8")
        os.replace(tmp, self.path)


def data_file_path() -> Path:
    base = Path(QStandardPaths.writableLocation(QStandardPaths.AppDataLocation))
    base.mkdir(parents=True, exist_ok=True)
    target = base / "tiles.json"
    old = base.parent / OLD_APP_NAME
    if not target.exists() and (old / "tiles.json").is_file():
        try:  # przeniesienie danych sprzed zmiany nazwy programu
            shutil.copy2(old / "tiles.json", target)
            if (old / "icons").is_dir():
                shutil.copytree(old / "icons", base / "icons", dirs_exist_ok=True)
        except OSError:
            pass
    return target


# --------------------------------------------------------------------------- #
#  Eksport / import wszystkich ustawień (tiles.json + folder icons)
# --------------------------------------------------------------------------- #

BUNDLE_JSON = "tiles.json"
BUNDLE_ICONS = "icons"


def _is_app_data_dir(folder: Path) -> bool:
    try:
        return folder.resolve() == data_file_path().parent.resolve()
    except OSError:
        return False


def export_bundle(store: "Store", dest: Path, overrides: dict = None) -> dict:
    """Zapisuje kafelki, ustawienia i wszystkie użyte ikony do wybranego folderu.
    Ikony trafiają do podfolderu icons, a w wyeksportowanym JSON-ie mają ścieżki względne."""
    if _is_app_data_dir(dest):
        raise ValueError("This is the program's own data folder – choose another folder.")
    data = copy.deepcopy(store.data)
    if overrides:
        data["settings"].update(overrides)
    out_icons = dest / BUNDLE_ICONS
    stats = {"tiles": len(data["tiles"]), "icons": 0, "missing": 0}
    done = {}  # źródło -> nazwa w eksporcie (ta sama ikona użyta wielokrotnie = jedna kopia)

    def pack(holder, key):
        name = holder.get(key) or ""
        if not name:
            return
        src = resolve_icon(name)
        if not src:
            stats["missing"] += 1
            return
        if src not in done:
            out_icons.mkdir(parents=True, exist_ok=True)
            fname = Path(src).name
            if fname in done.values():  # inna ikona o tej samej nazwie (np. ze ścieżki bezwzględnej)
                fname = f"{uuid.uuid4().hex[:6]}_{fname}"
            shutil.copy2(src, out_icons / fname)
            done[src] = fname
            stats["icons"] += 1
        holder[key] = done[src]

    for tab in data["tabs"]:
        pack(tab, "image")
    for t in data["tiles"]:
        pack(t, "icon")
        for it in t["items"]:
            pack(it, "image")
    dest.mkdir(parents=True, exist_ok=True)
    target = dest / BUNDLE_JSON
    tmp = target.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    os.replace(tmp, target)
    return stats


def find_bundle(folder: Path):
    """Folder z eksportem: tiles.json w nim samym albo w jego bezpośrednim podfolderze."""
    if (folder / BUNDLE_JSON).is_file():
        return folder
    subs = [d for d in sorted(folder.iterdir()) if d.is_dir() and (d / BUNDLE_JSON).is_file()] \
        if folder.is_dir() else []
    return subs[0] if len(subs) == 1 else None


def import_bundle(store: "Store", src: Path) -> dict:
    """Zastępuje kafelki i ustawienia zawartością folderu. Poprzedni plik JSON trafia do kopii."""
    bundle = find_bundle(src)
    if bundle is None:
        raise FileNotFoundError(f"No {BUNDLE_JSON} found in this folder.")
    if _is_app_data_dir(bundle):
        raise ValueError("This is the program's own data folder – choose the exported folder.")
    data = Store.parse(bundle / BUNDLE_JSON)  # błąd tutaj = nic nie zostaje zmienione
    backup = None
    if store.path.exists():
        backup = store.path.with_name("tiles.before_import.json")
        shutil.copy2(store.path, backup)
    n_icons = 0
    icons_src = bundle / BUNDLE_ICONS
    if icons_src.is_dir():
        icons_dir().mkdir(parents=True, exist_ok=True)
        for f in icons_src.iterdir():
            if f.is_file():
                shutil.copy2(f, icons_dir() / f.name)
                n_icons += 1
    if "window" in store.settings:  # rozmiar okna zostaje z tego komputera
        data["settings"]["window"] = store.settings["window"]
    store.data = data
    store.save()
    return {"tiles": len(data["tiles"]), "icons": n_icons, "backup": backup}


# --------------------------------------------------------------------------- #
#  Import skrótów (.lnk / .desktop / .url)
# --------------------------------------------------------------------------- #

def resolve_lnk_batch(paths):
    """Rozwiązuje cele wielu plików .lnk jednym wywołaniem PowerShella (tylko Windows)."""
    if not IS_WIN or not paths:
        return {}
    list_path = None
    try:
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False,
                                         encoding="utf-8") as f:
            json.dump([str(p) for p in paths], f)
            list_path = f.name
        script = (
            "[Console]::OutputEncoding=[Text.Encoding]::UTF8;"
            "$sh=New-Object -ComObject WScript.Shell;"
            "$paths=Get-Content -Raw -Encoding UTF8 -LiteralPath $env:TL_LIST | ConvertFrom-Json;"
            "$out=@();"
            "foreach($p in @($paths)){try{$l=$sh.CreateShortcut($p);"
            "$out+=[pscustomobject]@{path=$p;target=$l.TargetPath;"
            "args=$l.Arguments;cwd=$l.WorkingDirectory}}catch{}};"
            "ConvertTo-Json -InputObject @($out) -Compress"
        )
        proc = subprocess.run(
            ["powershell", "-NoProfile", "-NonInteractive", "-Command", script],
            capture_output=True, timeout=90,
            env=dict(os.environ, TL_LIST=list_path),
            creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        out = proc.stdout.decode("utf-8-sig", "replace").strip()
        data = json.loads(out) if out else []
        if isinstance(data, dict):
            data = [data]
        return {d["path"]: d for d in data if isinstance(d, dict) and "path" in d}
    except Exception:
        return {}
    finally:
        if list_path:
            try:
                os.remove(list_path)
            except OSError:
                pass


def _read_ini(path: Path) -> configparser.RawConfigParser:
    cp = configparser.RawConfigParser(strict=False)
    cp.optionxform = str  # zachowaj wielkość liter kluczy
    cp.read_string(path.read_text(encoding="utf-8-sig", errors="replace"))
    return cp


def item_from_desktop(p: Path):
    sec = _read_ini(p)["Desktop Entry"]
    name = sec.get("Name") or p.stem
    icon = sec.get("Icon", "")
    if sec.get("Type", "Application") == "Link":
        url = sec.get("URL", "")
        target = QUrl(url).toLocalFile() if url.startswith("file:") else url
        return make_item(name, target=target, origin=str(p), icon=icon)
    exec_ = sec.get("Exec", "")
    exec_ = re.sub(r"%[a-zA-Z]", "", exec_.replace("%%", "\0")).replace("\0", "%").strip()
    if not exec_:
        return None
    return make_item(name, command=exec_, cwd=sec.get("Path", ""), origin=str(p), icon=icon)


def item_from_url(p: Path):
    url = _read_ini(p)["InternetShortcut"].get("URL", "")
    return make_item(p.stem, target=url, origin=str(p)) if url else None


def parse_shortcuts(paths):
    """Zwraca (lista_skrótów, liczba_pominiętych)."""
    paths = [Path(p) for p in paths]
    resolved = resolve_lnk_batch([p for p in paths if p.suffix.lower() == ".lnk"])
    items, skipped = [], 0
    for p in paths:
        ext = p.suffix.lower()
        try:
            it = None
            if ext == ".lnk":
                r = resolved.get(str(p), {})
                it = make_item(p.stem, target=r.get("target", "") or "",
                               args=r.get("args", "") or "",
                               cwd=r.get("cwd", "") or "", origin=str(p))
            elif ext == ".desktop":
                it = item_from_desktop(p)
            elif ext == ".url":
                it = item_from_url(p)
            if it:
                items.append(it)
            else:
                skipped += 1
        except Exception:
            skipped += 1
    return items, skipped


URL_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]+://")


def expand_path(p: str) -> str:
    """Rozwija zmienne środowiskowe (%APPDATA%, $HOME) i ~ w ścieżce."""
    if not p or URL_RE.match(p):
        return p
    return os.path.expanduser(os.path.expandvars(p))


def path_item(path: str):
    if URL_RE.match(path):
        return make_item(path, target=path)
    p = os.path.normpath(path)
    return make_item(os.path.basename(expand_path(p)) or p, target=p)


def path_only_items(paths):
    """Z plików skrótów (.lnk / .desktop / .url) bierze tylko ścieżkę docelową.
    Zwraca (lista_elementów, liczba_pominiętych)."""
    full, skipped = parse_shortcuts(paths)
    out = []
    for it in full:
        target = it.get("target") or ""
        if not target and it.get("command"):
            try:
                exe = shlex.split(it["command"])[0]
            except ValueError:
                exe = ""
            target = (shutil.which(exe) or exe) if exe else ""
        if target:
            out.append(make_item(it["name"], target=target, icon=it.get("icon", "")))
        else:
            skipped += 1
    return out, skipped


def items_from_paths(paths):
    """Pliki zrzucone na okno: skróty są importowane, reszta dodawana jako zwykłe ścieżki."""
    sc = [p for p in paths if p.is_file() and p.suffix.lower() in SHORTCUT_EXT]
    items, skipped = parse_shortcuts(sc) if sc else ([], 0)
    items += [path_item(str(p)) for p in paths if p not in sc]
    return items, skipped


def icons_dir() -> Path:
    return data_file_path().parent / "icons"


def resolve_icon(name):
    """Nazwa pliku z folderu icons (albo ścieżka bezwzględna) -> istniejąca ścieżka / None."""
    if not name:
        return None
    p = Path(name)
    if not p.is_absolute():
        p = icons_dir() / name
    return str(p) if p.is_file() else None


def tile_icon_pixmap(name, size):
    path = resolve_icon(name)
    if not path:
        return None
    pm = QIcon(path).pixmap(QSize(size, size))
    return None if pm.isNull() else pm


def load_tile_pixmap(path, target):
    """Wczytuje ikonę kafelka: PNG w pełnej rozdzielczości, SVG renderowany odpowiednio dużo."""
    if path.lower().endswith(".svg"):
        side = int(min(1024, max(64, target * 2)))
        pm = QIcon(path).pixmap(QSize(side, side))
    else:
        pm = QPixmap(path)
        if pm.isNull():
            pm = QIcon(path).pixmap(QSize(512, 512))
    return None if pm.isNull() else pm


def import_icon(src, tile_id, old=""):
    """Kopiuje wybraną ikonę (PNG/SVG…) do folderu icons obok pliku JSON; zwraca nazwę pliku."""
    d = icons_dir()
    d.mkdir(parents=True, exist_ok=True)
    dst = d / f"{tile_id}_{uuid.uuid4().hex[:6]}{Path(src).suffix.lower()}"
    shutil.copy2(src, dst)
    if old and not Path(old).is_absolute():
        try:
            (d / old).unlink()
        except OSError:
            pass
    return dst.name


# --------------------------------------------------------------------------- #
#  Uruchamianie
# --------------------------------------------------------------------------- #

def open_path(path: str):
    if IS_WIN:
        os.startfile(path)  # noqa
    else:
        QDesktopServices.openUrl(QUrl.fromLocalFile(path))


def reveal_file(path: Path):
    if IS_WIN:
        subprocess.Popen(f'explorer /select,"{path}"')
    elif shutil.which("dolphin"):  # Kubuntu / KDE
        subprocess.Popen(["dolphin", "--select", str(path)], start_new_session=True)
    else:
        QDesktopServices.openUrl(QUrl.fromLocalFile(str(path.parent)))


def launch_item(item: dict):
    """Otwiera skrót. Zwraca None, gdy OK, albo tekst błędu."""
    try:
        command = (item.get("command") or "").strip()
        target = expand_path((item.get("target") or "").strip())
        args = (item.get("args") or "").strip()
        origin = item.get("origin") or ""
        cwd = expand_path(item.get("cwd") or "") or None
        if cwd and not os.path.isdir(cwd):
            cwd = None
        posix_kw = {} if IS_WIN else {"start_new_session": True}

        if command:
            subprocess.Popen(shlex.split(command), cwd=cwd, stdin=subprocess.DEVNULL,
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                             **posix_kw)
            return None
        if re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]+://", target):
            QDesktopServices.openUrl(QUrl(target))
            return None
        if target and not os.path.exists(target) and os.sep not in target and "/" not in target:
            target = shutil.which(target) or target  # samo polecenie, np. "kcalc"
        if target and os.path.exists(target):
            if args and IS_WIN:
                subprocess.Popen(f'"{target}" {args}',
                                 cwd=cwd or (os.path.dirname(target) or None))
            elif args:
                subprocess.Popen([target] + shlex.split(args), cwd=cwd, **posix_kw)
            else:
                open_path(target)
            return None
        if origin and os.path.exists(origin):
            open_path(origin)
            return None
        return f"Shortcut target not found:\n{target or origin or '(empty shortcut)'}"
    except Exception as e:  # noqa
        return f"Could not open:\n{e}"


# --------------------------------------------------------------------------- #
#  Ikony i kolory
# --------------------------------------------------------------------------- #

_provider = None


def provider() -> QFileIconProvider:
    global _provider
    if _provider is None:
        _provider = QFileIconProvider()
    return _provider


def builtin_svg(icon_id, color):
    main = QColor(color if QColor(color).isValid() else DEFAULT_FOLDER_COLOR)
    dark = main.darker(130).name()
    glyph = text_color_for(main).name()
    main = main.name()
    body = (f'<path d="M6 14A4 4 0 0 1 10 10H24L30 16H54A4 4 0 0 1 58 20V50A4 4 0 0 1 54 54'
            f'H10A4 4 0 0 1 6 50Z" fill="{dark}"/>')
    if icon_id == "open":
        front = (f'<path d="M12 54L18 31Q19 27 23 27H61Q63.5 27 62.8 30L57 51Q56 54 52.5 54Z" '
                 f'fill="{main}"/>')
    else:
        front = f'<rect x="6" y="22" width="52" height="32" rx="4" fill="{main}"/>'
    g = ""
    if icon_id == "star":
        import math
        pts = []
        for i in range(10):
            r = 10.5 if i % 2 == 0 else 4.4
            a = math.radians(-90 + 36 * i)
            pts.append(f"{32 + r * math.cos(a):.2f},{38.5 + r * math.sin(a):.2f}")
        g = f'<polygon points="{" ".join(pts)}" fill="{glyph}"/>'
    elif icon_id == "gear":
        import math
        pts = []
        for i in range(8):  # 8 trapezoid teeth
            for off, r in ((-16, 8.6), (-9, 11.8), (9, 11.8), (16, 8.6)):
                a = math.radians(45 * i + off)
                pts.append(f"{32 + r * math.cos(a):.2f},{38 + r * math.sin(a):.2f}")
        g = (f'<polygon points="{" ".join(pts)}" fill="{glyph}" stroke="{glyph}" '
             f'stroke-width="1.2" stroke-linejoin="round"/><circle cx="32" cy="38" r="4.2" fill="{main}"/>')
    elif icon_id == "image":
        g = (f'<circle cx="43" cy="31" r="3.2" fill="{glyph}"/>'
             f'<path d="M17 49L28 35L35 43.5L40 38L48 49Z" fill="{glyph}"/>')
    elif icon_id == "heart":
        g = (f'<path d="M32 48C22 41 19 35 22.5 31.5C25.5 28.5 30 30 32 33.5C34 30 38.5 28.5 '
             f'41.5 31.5C45 35 42 41 32 48Z" fill="{glyph}"/>')
    elif icon_id == "document":  # sheet with a folded corner and text lines
        g = (f'<path d="M23.5 27H35.5L43 34.5V48.5Q43 50.5 41 50.5H23.5Q21.5 50.5 21.5 48.5V29'
             f'Q21.5 27 23.5 27Z" fill="{glyph}"/>'
             f'<path d="M35.5 27V34.5H43M26 34H31M26 39.5H38.5M26 45H38.5" fill="none" stroke="{main}" '
             f'stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>')
    elif icon_id == "download":
        g = (f'<path d="M32 28V41M26 36L32 42L38 36M25 48H39" stroke="{glyph}" stroke-width="3.4" '
             f'stroke-linecap="round" stroke-linejoin="round" fill="none"/>')
    elif icon_id == "game":  # Xbox-style gamepad
        dots = "".join(f'<circle cx="{x}" cy="{y}" r="1.35" fill="{main}"/>'
                       for x, y in ((40.5, 33.6), (40.5, 39), (37.8, 36.3), (43.2, 36.3)))
        g = (f'<path d="M22 30.5C25 29 28 30.5 32 30.5S39 29 42 30.5C47 32 50 41 50.5 46.5'
             f'C51 52 46.5 53 43.5 49.5L39.5 45H24.5L20.5 49.5C17.5 53 13 52 13.5 46.5'
             f'C14 41 17 32 22 30.5Z" fill="{glyph}"/>'
             f'<circle cx="23" cy="36.3" r="3.1" fill="{main}"/>'
             f'<circle cx="35.8" cy="41.6" r="2.7" fill="{main}"/>'
             f'<path d="M28.2 39V44.4M25.5 41.7H30.9" stroke="{main}" stroke-width="1.9"/>'
             f'<circle cx="32" cy="34" r="1.7" fill="{main}"/>{dots}')
    elif icon_id == "headphones":  # filled
        g = (f'<path d="M19.8 42V38A12.2 12.2 0 0 1 44.2 38V42" fill="none" stroke="{glyph}" '
             f'stroke-width="3.6"/><g fill="{glyph}">'
             f'<rect x="20" y="37.7" width="6.6" height="13.8" rx="3.3"/>'
             f'<rect x="37.4" y="37.7" width="6.6" height="13.8" rx="3.3"/>'
             f'<rect x="16.8" y="40.6" width="5" height="8" rx="2.2"/>'
             f'<rect x="42.2" y="40.6" width="5" height="8" rx="2.2"/></g>')
    elif icon_id == "speaker":
        g = (f'<path d="M20 34H25L32 28V48L25 42H20Z" fill="{glyph}" stroke="{glyph}" '
             f'stroke-width="1.5" stroke-linejoin="round"/>'
             f'<path d="M36.5 33Q40 38 36.5 43M41 29.5Q47 38 41 46.5" fill="none" stroke="{glyph}" '
             f'stroke-width="2.8" stroke-linecap="round"/>')
    elif icon_id == "film":  # film frame with a play triangle
        rows = "".join(f"M15.5 {25.2 + 3.64 * k:.2f}H20.5M43.5 {25.2 + 3.64 * k:.2f}H48.5"
                       for k in range(1, 7))
        g = (f'<g stroke="{glyph}" stroke-linejoin="round"><path d="{rows}" stroke-width="1.5"/>'
             f'<path d="M15.5 25.2H48.5V50.7H15.5ZM20.5 25.2V50.7M43.5 25.2V50.7" fill="none" '
             f'stroke-width="2"/><path d="M27.5 32L38.5 38L27.5 44Z" fill="{glyph}" stroke-width="2"/></g>')
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">{body}{front}{g}</svg>')


@lru_cache(maxsize=256)
def builtin_pixmap(icon_id, color, size=128):
    r = QSvgRenderer(QByteArray(builtin_svg(icon_id, color).encode("utf-8")))
    pm = QPixmap(size, size)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    r.render(p, QRectF(0, 0, size, size))
    p.end()
    return pm


def tint_pixmap(pm: QPixmap, color) -> QPixmap:
    """Koloruje całą ikonę (sylwetkę z kanału alfa) podanym kolorem."""
    out = QPixmap(pm.size())
    out.fill(Qt.transparent)
    p = QPainter(out)
    p.drawPixmap(0, 0, pm)
    p.setCompositionMode(QPainter.CompositionMode_SourceIn)
    p.fillRect(out.rect(), QColor(color))
    p.end()
    return out


@lru_cache(maxsize=256)
def custom_pixmap(path, tint, mtime, size=256):
    pm = load_tile_pixmap(path, size)
    if pm is None:
        return None
    if max(pm.width(), pm.height()) > size:
        pm = pm.scaled(size, size, Qt.KeepAspectRatio, Qt.SmoothTransformation)
    return tint_pixmap(pm, tint) if tint else pm


def item_icon(item: dict) -> QIcon:
    if item.get("builtin") in BUILTIN_IDS:
        return QIcon(builtin_pixmap(item["builtin"], item.get("tint") or DEFAULT_FOLDER_COLOR))
    img = resolve_icon(item.get("image"))
    if img:
        try:
            pm = custom_pixmap(img, item.get("tint") or "", int(os.path.getmtime(img)))
        except OSError:
            pm = None
        if pm is not None:
            return QIcon(pm)
    ic = QIcon()
    for key in ("target", "origin"):
        path = expand_path(item.get(key) or "")
        if path and os.path.exists(path):
            ic = provider().icon(QFileInfo(path))
            break
    if ic.isNull() and item.get("icon"):
        name = item["icon"]
        ic = QIcon(name) if os.path.isabs(name) else QIcon.fromTheme(name)
    if ic.isNull():
        ic = provider().icon(QFileIconProvider.File)
    return ic


def item_pixmap(item: dict, size: int):
    pm = item_icon(item).pixmap(QSize(size, size))
    return None if pm.isNull() else pm


def text_color_for(c: QColor) -> QColor:
    lum = 0.299 * c.red() + 0.587 * c.green() + 0.114 * c.blue()
    return QColor(20, 20, 20) if lum > 175 else QColor(255, 255, 255)


def color_icon(hex_color: str) -> QIcon:
    pm = QPixmap(16, 16)
    pm.fill(QColor(hex_color))
    return QIcon(pm)


# --------------------------------------------------------------------------- #
#  Widgety kafelków
# --------------------------------------------------------------------------- #

class BaseTile(QWidget):
    clicked = Signal()

    def __init__(self, w: int, h: int):
        super().__init__()
        self.setFixedSize(w, h)
        self.setCursor(Qt.PointingHandCursor)
        self._hover = False
        self._pressed = False

    def enterEvent(self, e):
        self._hover = True
        self.update()

    def leaveEvent(self, e):
        self._hover = False
        self._pressed = False
        self.update()

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self._pressed = True
            self.update()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton and self._pressed:
            self._pressed = False
            self.update()
            if self.rect().contains(e.position().toPoint()):
                self.clicked.emit()


class TileWidget(BaseTile):
    menuRequested = Signal(str, QPoint)
    dropped = Signal(str, list)
    reordered = Signal(str, str)
    draggable = False

    def mousePressEvent(self, e):
        self._start = e.position().toPoint()
        super().mousePressEvent(e)

    def mouseMoveEvent(self, e):
        if not (self.draggable and self._pressed) or (e.position().toPoint() - self._start
                ).manhattanLength() < QApplication.startDragDistance():
            return
        drag, mime = QDrag(self), QMimeData()
        mime.setData(TILE_MIME, self.tile["id"].encode())
        drag.setMimeData(mime)
        drag.setPixmap(self.grab())
        drag.setHotSpot(self._start)
        self._pressed = self._hover = False
        drag.exec(Qt.MoveAction)

    def __init__(self, tile: dict, w: int, h: int):
        super().__init__(w, h)
        self.tile = tile
        self.setAcceptDrops(True)
        self.reload()

    def reload(self, tile=None):
        """Wczytuje ikonę i podpowiedź od nowa (np. po zmianie ustawień w podglądzie)."""
        if tile is not None:
            self.tile = tile
        t = self.tile
        items = t["items"]
        self._pm, self._custom = None, False
        path = resolve_icon(t.get("icon"))
        if t.get("icon_builtin") in BUILTIN_IDS:  # built-in folder, laid out like a custom icon
            side = min(1024, max(256, max(self.width(), self.height()) * 2))
            self._pm = builtin_pixmap(t["icon_builtin"], t.get("icon_tint") or DEFAULT_FOLDER_COLOR, side)
            self._custom = True
        elif path:
            self._pm = load_tile_pixmap(path, max(self.width(), self.height()))
            self._custom = self._pm is not None
            if self._custom and t.get("icon_tint"):
                self._pm = tint_pixmap(self._pm, t["icon_tint"])
        if not self._custom:
            self._pm = item_pixmap(items[0], 64) if items else None
        if not items:
            tip = f"{t['name']}\nEmpty tile – click to add shortcuts"
        elif t["mode"] == "single":
            first = items[0]
            tip = f"{t['name']}\n→ {first.get('target') or first.get('command') or first.get('origin')}"
        else:
            tip = f"{t['name']}\nShortcuts: {len(items)}"
        self.setToolTip(tip)
        self.update()

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls() or e.mimeData().hasFormat(TILE_MIME):
            e.acceptProposedAction()

    def dropEvent(self, e):
        if e.mimeData().hasFormat(TILE_MIME):
            e.acceptProposedAction()
            self.reordered.emit(bytes(e.mimeData().data(TILE_MIME)).decode(), self.tile["id"])
            return
        paths = [u.toLocalFile() for u in e.mimeData().urls() if u.isLocalFile()]
        if paths:
            e.acceptProposedAction()
            self.dropped.emit(self.tile["id"], paths)

    def contextMenuEvent(self, e):
        self.menuRequested.emit(self.tile["id"], e.globalPos())

    @staticmethod
    def _place(w, h, tw, th, align, margin):
        """Lewy-górny róg obrazu o rozmiarze tw x th w obszarze w x h wg kodu wyrównania."""
        ax = {"l": 0, "tl": 0, "bl": 0, "r": 1, "tr": 1, "br": 1}.get(align, 0.5)
        ay = {"t": 0, "tl": 0, "tr": 0, "b": 1, "bl": 1, "br": 1}.get(align, 0.5)
        return margin + (w - 2 * margin - tw) * ax, margin + (h - 2 * margin - th) * ay

    def _name_layout(self, w, h):
        """Font, rectangle, alignment flags and vertical position ('t', 'm', 'b') of the tile name."""
        t = self.tile
        f = QFont(self.font())
        if t.get("name_font"):
            f.setFamilies([t["name_font"]])  # setFamily() loses to the style sheet's family list
        f.setPointSizeF(t.get("name_size") or 10.5)
        f.setWeight(QFont.DemiBold)
        longest = max(t["name"].split(), key=len, default="")
        while f.pointSizeF() > NAME_MIN and QFontMetrics(f).horizontalAdvance(longest) > w - 24:
            f.setPointSizeF(f.pointSizeF() - 0.5)  # don't cut a long word at large sizes
        align = t.get("name_align", "auto")
        align = "bl" if align == "auto" else align
        ax = Qt.AlignLeft if align in ("tl", "l", "bl") else (
            Qt.AlignRight if align in ("tr", "r", "br") else Qt.AlignHCenter)
        pos = "t" if align in ("tl", "t", "tr") else ("b" if align in ("bl", "b", "br") else "m")
        top = 28 if pos == "t" and t["mode"] == "list" else 8  # stay below the shortcut counter
        rect = QRectF(12, top, w - 24, h - top - 10)
        ay = {"t": Qt.AlignTop, "m": Qt.AlignVCenter, "b": Qt.AlignBottom}[pos]
        return f, rect, ax | ay, pos

    def _name_height(self, w, h):
        f, rect, _, _ = self._name_layout(w, h)
        box = QFontMetrics(f).boundingRect(rect.toRect(), Qt.TextWordWrap, self.tile["name"])
        return min(box.height(), int(rect.height()))

    def _icon_top(self, w, h, box):
        """Automatic icon position: in the free space beside the name."""
        t = self.tile
        pos = self._name_layout(w, h)[3]
        if not t.get("show_name", True) or pos == "m":
            return max(10, (h - 52 - box) / 2)
        reserve = max(52, self._name_height(w, h) + 20)
        y = max(4, (h - reserve - box) / 2)
        return h - y - box if pos == "t" else y

    def _paint_custom_icon(self, p, w, h, small):
        t = self.tile
        mode = t.get("icon_mode", "fit")
        align = t.get("icon_align", "auto")
        pm = self._pm
        pw, ph = max(1, pm.width()), max(1, pm.height())
        src = QRectF(pm.rect())
        if mode == "stretch":
            p.drawPixmap(QRectF(0, 0, w, h), pm, src)
        elif mode == "fill":  # pokrycie całego kafelka z przycięciem; wyrównanie wybiera, co zostaje
            k = max(w / pw, h / ph)
            tw, th = pw * k, ph * k
            x, y = self._place(w, h, tw, th, align if align != "auto" else "c", 0)
            p.save()
            p.setClipRect(QRectF(0, 0, w, h), Qt.IntersectClip)
            p.drawPixmap(QRectF(x, y, tw, th), pm, src)
            p.restore()
        else:
            m = min(w, h)
            scale = int(t.get("icon_scale", 0))
            box = m * (scale / 100.0 if scale else (0.6 if small else 0.44))
            k = min(box / pw, box / ph)
            tw, th = pw * k, ph * k
            if align == "auto":
                x = (w - tw) / 2
                y = (h - th) / 2 if small else self._icon_top(w, h, box) + (box - th) / 2
            else:
                x, y = self._place(w, h, tw, th, align, 10)
            p.drawPixmap(QRectF(x, y, tw, th), pm, src)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.TextAntialiasing)
        p.setRenderHint(QPainter.SmoothPixmapTransform)
        t = self.tile
        r = self.rect()
        w, h = r.width(), r.height()
        base = QColor(t["color"])
        col = base.darker(118) if self._pressed else (base.lighter(112) if self._hover else base)
        p.setRenderHint(QPainter.Antialiasing)
        clip = QPainterPath()
        clip.addRoundedRect(QRectF(r), RADIUS, RADIUS)
        p.setClipPath(clip)
        p.fillRect(r, col)

        small = t.get("size") == "small"
        show_name = bool(t.get("show_name", True)) and not small
        cover = self._custom and t.get("icon_mode", "fit") in ("fill", "stretch")
        fg = QColor(255, 255, 255) if (cover and show_name) else text_color_for(base)
        if t.get("name_color"):
            fg = QColor(t["name_color"])

        if self._custom:
            self._paint_custom_icon(p, w, h, small)
            if cover and (self._hover or self._pressed):
                p.fillRect(r, QColor(0, 0, 0, 55) if self._pressed else QColor(255, 255, 255, 28))
        else:
            m = min(w, h)
            s = int(m * (0.6 if small else 0.34))
            ix = (w - s) // 2
            iy = (h - s) // 2 if small else int(self._icon_top(w, h, s))
            if self._pm:
                pw, ph = self._pm.width(), self._pm.height()
                k = min(s / pw, s / ph)
                tw, th = max(1, int(pw * k)), max(1, int(ph * k))
                p.drawPixmap(QRect(ix + (s - tw) // 2, iy + (s - th) // 2, tw, th), self._pm)
            else:
                letter = (t["name"].strip()[:1] or "?").upper()
                f = QFont(self.font())
                f.setPixelSize(int(s * 0.95))
                p.setFont(f)
                c = QColor(fg)
                c.setAlpha(210)
                p.setPen(c)
                p.drawText(QRect(ix, iy, s, s), Qt.AlignCenter, letter)

        if cover and show_name:  # przyciemniony pas pod nazwą, żeby była czytelna na obrazie
            _, rect, _, pos = self._name_layout(w, h)
            th = self._name_height(w, h)
            band = max(80, th + 44)
            y = {"t": 0, "m": (h - band) / 2, "b": h - band}[pos]
            g = QLinearGradient(0, y, 0, y + band)
            clear, dark = QColor(0, 0, 0, 0), QColor(0, 0, 0, 170)
            for at, c in {"t": ((0, dark), (1, clear)), "m": ((0, clear), (0.5, dark), (1, clear)),
                          "b": ((0, clear), (1, dark))}[pos]:
                g.setColorAt(at, c)
            p.fillRect(QRectF(0, y, w, band), g)

        if not small and t["mode"] == "list":
            f = QFont(self.font())
            f.setPointSizeF(9.5)
            p.setFont(f)
            p.setPen(fg)
            p.drawText(QRect(w - 70, 8, 62, 20), Qt.AlignRight | Qt.AlignVCenter,
                       f"≡ {len(t['items'])}")

        if show_name:
            f, rect, flags, _ = self._name_layout(w, h)
            p.setFont(f)
            p.setPen(fg)
            opt = QTextOption(flags)
            opt.setWrapMode(QTextOption.WordWrap)
            p.drawText(rect, t["name"], opt)

        if self._hover:
            p.setPen(QPen(QColor(255, 255, 255, 120), 3))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(QRectF(r).adjusted(1.5, 1.5, -1.5, -1.5), RADIUS, RADIUS)


class AddTileWidget(BaseTile):
    def __init__(self, size: int):
        super().__init__(size, size)
        self.setToolTip("Add a new tile")

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.TextAntialiasing)
        r = self.rect()
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(QPen(QColor("#48506a"), 1.5, Qt.DashLine))
        p.setBrush(QColor("#2c303c" if self._hover else "#1a1c23"))
        p.drawRoundedRect(QRectF(r).adjusted(1, 1, -1, -1), RADIUS, RADIUS)
        cx, cy, L = r.width() // 2, r.height() // 2 - 8, int(r.width() * 0.11)
        p.setPen(QPen(QColor(200, 200, 200), 3))
        p.drawLine(cx - L, cy, cx + L, cy)
        p.drawLine(cx, cy - L, cx, cy + L)
        p.setPen(QColor(150, 150, 150))
        p.drawText(r.adjusted(12, 0, -12, -12), Qt.AlignLeft | Qt.AlignBottom, "New tile")


class TileGrid(QScrollArea):
    tileClicked = Signal(str, QWidget)
    tileMenu = Signal(str, QPoint)
    tileDropped = Signal(str, list)
    addClicked = Signal()
    tileReordered = Signal(str, str)
    draggable = False

    MARGIN_X, MARGIN_TOP, MARGIN_BOTTOM = 28, 8, 24

    def __init__(self):
        super().__init__()
        self.setWidgetResizable(False)
        self.setFrameShape(QFrame.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.inner = QWidget()
        self.setWidget(self.inner)
        self.widgets = []
        self.spans = []
        self.cell = 74  # bok małego kafelka
        self.free = False

    def set_tiles(self, tiles, settings):
        for w in self.widgets:
            w.setParent(None)
            w.deleteLater()
        self.widgets, self.spans = [], []
        self.cell = max(40, (medium_size(settings) - SPACING) // 2)
        c = self.cell
        # with own sizes the tiles no longer fit a common cell grid
        self.free = any(custom_size(settings, k) for k in CUSTOM_SIZES)
        for t in tiles:
            cw, ch = SIZE_SPANS.get(t.get("size", "medium"), (2, 2))
            w = TileWidget(t, *tile_dims(t.get("size", "medium"), settings))
            w.setParent(self.inner)
            w.clicked.connect(lambda tid=t["id"], w=w: self.tileClicked.emit(tid, w))
            w.menuRequested.connect(self.tileMenu.emit)
            w.dropped.connect(self.tileDropped.emit)
            w.reordered.connect(self.tileReordered.emit)
            w.draggable = self.draggable
            self.widgets.append(w)
            self.spans.append((cw, ch))
        add = AddTileWidget(2 * c + SPACING)
        add.setParent(self.inner)
        add.clicked.connect(self.addClicked.emit)
        self.widgets.append(add)
        self.spans.append((2, 2))
        self._relayout()

    def _relayout_free(self):
        """Each tile goes to the highest, then leftmost place where it fits."""
        sp, left = SPACING, self.MARGIN_X
        right = left + max(self.viewport().width() - 2 * left, max((w.width() for w in self.widgets), default=0))
        placed = []
        for w in self.widgets:
            tw, th = w.width(), w.height()
            xs = sorted({left, *(r.x() + r.width() + sp for r in placed)})
            ys = sorted({self.MARGIN_TOP, *(r.y() + r.height() + sp for r in placed)})
            spot = next(QRect(x, y, tw, th) for y in ys for x in xs
                        if x + tw <= right and not any(
                            r.adjusted(-sp, -sp, sp, sp).intersects(QRect(x, y, tw, th)) for r in placed))
            placed.append(spot)
            w.move(spot.topLeft())
            w.show()
        height = max((r.y() + r.height() for r in placed), default=0) + self.MARGIN_BOTTOM
        self.inner.setFixedSize(max(self.viewport().width(), 1), max(height, 1))

    def _relayout(self):
        if self.free:
            return self._relayout_free()
        c, sp = self.cell, SPACING
        avail = self.viewport().width() - 2 * self.MARGIN_X
        ncols = max(4, ((avail + sp) // (c + sp)) // 2 * 2)  # parzysta liczba komórek, min. 4
        occ = []  # zajętość komórek siatki
        used_rows = 0
        for w, (cw, ch) in zip(self.widgets, self.spans):
            step_c = 1 if cw == 1 else 2
            step_r = 1 if ch == 1 else 2
            r, placed = 0, False
            while not placed:
                while len(occ) < r + ch:
                    occ.append([False] * ncols)
                for col in range(0, ncols - cw + 1, step_c):
                    if all(not occ[rr][cc] for rr in range(r, r + ch)
                           for cc in range(col, col + cw)):
                        for rr in range(r, r + ch):
                            for cc in range(col, col + cw):
                                occ[rr][cc] = True
                        w.move(self.MARGIN_X + col * (c + sp), self.MARGIN_TOP + r * (c + sp))
                        w.show()
                        used_rows = max(used_rows, r + ch)
                        placed = True
                        break
                if not placed:
                    r += step_r
        height = self.MARGIN_TOP + used_rows * (c + sp) - sp + self.MARGIN_BOTTOM
        self.inner.setFixedSize(max(self.viewport().width(), 1), max(height, 1))

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._relayout()


# --------------------------------------------------------------------------- #
#  Okna dialogowe
# --------------------------------------------------------------------------- #

def fit_to_screen(win):
    """Keeps the whole window (with title bar) inside the visible screen area."""
    scr = (win.parentWidget().screen() if win.parentWidget() else win.screen())
    a = scr.availableGeometry()
    extra_w = max(16, win.frameGeometry().width() - win.width())
    extra_h = max(40, win.frameGeometry().height() - win.height())
    win.resize(min(win.width(), a.width() - extra_w), min(win.height(), a.height() - extra_h))
    f = win.frameGeometry()
    f.moveCenter(a.center())
    win.move(max(a.left(), f.left()), max(a.top(), f.top()))


class FitDialog(QDialog):
    def showEvent(self, e):
        super().showEvent(e)
        QTimer.singleShot(0, lambda: fit_to_screen(self))


class TextDialog(FitDialog):
    """Large text prompt with a wrapping multi-line field. Enter confirms."""

    def __init__(self, parent, title, label, text=""):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.edit = QPlainTextEdit(text)
        self.edit.setWordWrapMode(QTextOption.WrapAtWordBoundaryOrAnywhere)
        self.edit.setTabChangesFocus(True)
        self.edit.selectAll()
        self.edit.installEventFilter(self)
        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 18, 20, 18)
        lay.setSpacing(12)
        lay.addWidget(QLabel(label))
        lay.addWidget(self.edit, 1)
        lay.addWidget(bb)
        self.resize(720, 280)
        self.edit.setFocus()

    def eventFilter(self, obj, ev):
        if ev.type() == QEvent.KeyPress and ev.key() in (Qt.Key_Return, Qt.Key_Enter):
            self.accept()
            return True
        return super().eventFilter(obj, ev)

    def value(self) -> str:
        return " ".join(self.edit.toPlainText().splitlines())  # names and paths are one line


def ask_text(parent, title, label, text=""):
    dlg = TextDialog(parent, title, label, text)
    ok = dlg.exec() == QDialog.Accepted
    return dlg.value(), ok


class OptionalColor(QWidget):
    """Wiersz: etykieta + próbka koloru + „Choose…” + reset do wartości automatycznej."""
    changed = Signal()

    def __init__(self, label, value, auto, title, auto_text="Auto", auto_label="auto", parent=None):
        super().__init__(parent)
        self.value = value or ""
        self.auto = auto  # funkcja zwracająca kolor „automatyczny”
        self.title = title
        self.auto_label = auto_label
        self.label = QLabel(label)
        self.swatch = QLabel()
        self.swatch.setFixedSize(30, 30)
        self.swatch.setAlignment(Qt.AlignCenter)
        b_pick = QPushButton("Choose…")
        b_pick.clicked.connect(self.pick)
        b_auto = QPushButton(auto_text)
        b_auto.clicked.connect(self.reset)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(6)
        for wdg in (self.label, self.swatch, b_pick, b_auto):
            lay.addWidget(wdg)
        self.refresh()

    def refresh(self):
        col = QColor(self.value or self.auto())
        self.swatch.setStyleSheet(f"background: {col.name()}; border: 1px solid #555; "
                                  f"color: {text_color_for(col).name()}; font-size: 8pt;")
        self.swatch.setText("" if self.value else self.auto_label)

    def pick(self):
        c = QColorDialog.getColor(QColor(self.value or self.auto()), self, self.title)
        if c.isValid():
            self.value = c.name()
            self.refresh()
            self.changed.emit()

    def reset(self):
        self.value = ""
        self.refresh()
        self.changed.emit()


class IconLayoutDialog(FitDialog):
    """Rozmiar, wypełnienie i wyrównanie własnej ikony kafelka – z podglądem na żywo."""

    def __init__(self, probe_tile: dict, medium: int, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Tile icon layout")
        self.tile = copy.deepcopy(probe_tile)
        w, h = tile_dims(self.tile.get("size", "medium"), medium)

        self.preview = TileWidget(self.tile, w, h)
        self.preview.setCursor(Qt.ArrowCursor)
        prev_box = QVBoxLayout()
        prev_box.addWidget(QLabel("Preview"))
        prev_box.addWidget(self.preview)
        prev_box.addStretch()

        self.mode = QComboBox()
        self.mode.setItemDelegate(QStyledItemDelegate(self.mode))  # enables ::item styles
        for key, label in ICON_MODES:
            self.mode.addItem(label, key)
        self.mode.setCurrentIndex(max(0, self.mode.findData(self.tile["icon_mode"])))
        self.mode.currentIndexChanged.connect(self.changed)

        self.scale = int(self.tile.get("icon_scale", 0))  # 0 = auto
        self.slider = QSlider(Qt.Horizontal)
        self.slider.setRange(10, 100)
        self.slider.setValue(self.scale or 44)
        self.slider.valueChanged.connect(self.on_slider)
        self.scale_lbl = QLabel()
        self.scale_lbl.setMinimumWidth(48)
        b_auto_scale = QPushButton("Auto")
        b_auto_scale.clicked.connect(self.auto_scale)
        srow = QHBoxLayout()
        srow.setSpacing(6)
        srow.addWidget(self.slider, 1)
        srow.addWidget(self.scale_lbl)
        srow.addWidget(b_auto_scale)

        self.align = self.tile.get("icon_align", "auto")
        self.group = QButtonGroup(self)
        self.group.setExclusive(True)
        self.align_btns = {}
        grid = QGridLayout()
        grid.setSpacing(4)
        for r, row in enumerate(ALIGN_GRID):
            for c, code in enumerate(row):
                b = QPushButton(ALIGN_ARROWS[code])
                b.setCheckable(True)
                b.setFixedSize(40, 34)
                b.setStyleSheet("QPushButton { padding: 0; font-size: 12pt; }")
                b.clicked.connect(lambda _=False, code=code: self.set_align(code))
                self.group.addButton(b)
                self.align_btns[code] = b
                grid.addWidget(b, r, c)
        b_auto = QPushButton("Auto (above name)")
        b_auto.setCheckable(True)
        b_auto.clicked.connect(lambda: self.set_align("auto"))
        self.group.addButton(b_auto)
        self.align_btns["auto"] = b_auto
        grid.addWidget(b_auto, 3, 0, 1, 3)
        grid.setColumnStretch(3, 1)

        self.show_name = QCheckBox("Show tile name")
        self.show_name.setChecked(bool(self.tile.get("show_name", True)))
        self.show_name.toggled.connect(self.changed)

        self.tint_pick = OptionalColor("Icon color:", self.tile.get("icon_tint", ""),
                                       lambda: DEFAULT_FOLDER_COLOR if self.tile.get("icon_builtin")
                                       else "#ffffff", "Tile icon color",
                                       auto_text="No color", auto_label="none")
        self.tint_pick.changed.connect(self.changed)

        self.align_hint = QLabel()
        self.align_hint.setWordWrap(True)
        self.align_hint.setStyleSheet("color: #8a8a8a;")

        ctrl = QVBoxLayout()
        ctrl.setSpacing(8)
        ctrl.addWidget(QLabel("Display mode"))
        ctrl.addWidget(self.mode)
        ctrl.addWidget(QLabel("Icon size (% of the tile's shorter side)"))
        ctrl.addLayout(srow)
        ctrl.addWidget(QLabel("Alignment"))
        ctrl.addLayout(grid)
        ctrl.addWidget(self.align_hint)
        ctrl.addWidget(self.tint_pick)
        tint_hint = QLabel("Tinting turns the icon into a single-color silhouette – "
                           "works best with transparent backgrounds.")
        tint_hint.setWordWrap(True)
        tint_hint.setStyleSheet("color: #8a8a8a;")
        ctrl.addWidget(tint_hint)
        ctrl.addWidget(self.show_name)
        ctrl.addStretch()

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Apply")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        top = QHBoxLayout()
        top.setSpacing(24)
        top.addLayout(prev_box)
        top.addLayout(ctrl, 1)
        root = QVBoxLayout(self)
        root.addLayout(top, 1)
        root.addWidget(bb)
        self.setMinimumWidth(max(720, w + 420))
        self.changed()

    def on_slider(self, v):
        self.scale = v
        self.changed()

    def auto_scale(self):
        self.scale = 0
        self.changed()

    def set_align(self, code):
        self.align = code
        self.changed()

    def changed(self, *_):
        mode = self.mode.currentData()
        self.tile.update(icon_mode=mode, icon_scale=self.scale, icon_align=self.align,
                         show_name=self.show_name.isChecked(), icon_tint=self.tint_pick.value)
        self.slider.blockSignals(True)
        self.slider.setValue(self.scale or 44)
        self.slider.blockSignals(False)
        self.scale_lbl.setText(f"{self.scale}%" if self.scale else "auto")
        self.slider.setEnabled(mode == "fit")
        self.scale_lbl.setEnabled(mode == "fit")
        for code, b in self.align_btns.items():
            b.setChecked(code == self.align)
        self.align_btns["auto"].setEnabled(mode != "stretch")
        for code, b in self.align_btns.items():
            if code != "auto":
                b.setEnabled(mode != "stretch")
        self.align_hint.setText({
            "fit": "An icon smaller than the tile is placed at the chosen position.",
            "fill": "The icon covers the tile; alignment picks the visible part.",
            "stretch": "The image is stretched to the tile size (aspect ratio ignored)."}[mode])
        self.preview.reload(self.tile)

    def values(self) -> dict:
        return {"icon_mode": self.mode.currentData(), "icon_scale": self.scale,
                "icon_align": self.align, "show_name": self.show_name.isChecked(),
                "icon_tint": self.tint_pick.value}


def make_font_combo(saved: str) -> QComboBox:
    """Font family list that narrows while typing; the current data "" means the default font."""
    combo = QComboBox()
    combo.setEditable(True)
    combo.setInsertPolicy(QComboBox.NoInsert)
    combo.setItemDelegate(QStyledItemDelegate(combo))  # enables ::item styles
    combo.setMaxVisibleItems(12)
    combo.setStyleSheet(
        "QComboBox QLineEdit { background: transparent; border: none; padding: 0; }")
    combo.addItem("Default font", "")
    for family in QFontDatabase.families():
        if not QFontDatabase.isPrivateFamily(family):
            combo.addItem(family, family)
    if saved and combo.findData(saved) < 0:  # font from another computer: keep it
        combo.addItem(f"{saved} (not installed)", saved)
    combo.setCurrentIndex(combo.findData(saved))
    comp = combo.completer()  # search anywhere in the name while typing
    comp.setCompletionMode(QCompleter.PopupCompletion)
    comp.setFilterMode(Qt.MatchContains)
    comp.setCaseSensitivity(Qt.CaseInsensitive)
    comp.popup().setStyleSheet(
        "QAbstractItemView { background: #1f222a; color: #eceef4; border: 1px solid #333846;"
        " padding: 0; outline: 0; }"  # no padding: QCompleter ignores it when sizing the popup
        "QAbstractItemView::item { min-height: 28px; padding: 0 8px; }"
        "QAbstractItemView::item:hover, QAbstractItemView::item:selected {"
        " background: #3a4266; color: white; }")
    comp.popup().setItemDelegate(QStyledItemDelegate(comp.popup()))  # enables ::item styles
    comp.setMaxVisibleItems(10)
    comp.activated[str].connect(
        lambda text: combo.setCurrentIndex(combo.findText(text)))
    combo.lineEdit().editingFinished.connect(  # text not picked from the list is discarded
        lambda: combo.setEditText(combo.itemText(combo.currentIndex())))
    return combo


class TextLayoutDialog(FitDialog):
    """Font size and position of the tile name, with a live preview."""

    def __init__(self, probe_tile: dict, medium: int, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Tile text layout")
        self.tile = copy.deepcopy(probe_tile)
        w, h = tile_dims(self.tile.get("size", "medium"), medium)
        self.preview = TileWidget(self.tile, w, h)
        self.preview.setCursor(Qt.ArrowCursor)
        prev_box = QVBoxLayout()
        prev_box.addWidget(QLabel("Preview"))
        prev_box.addWidget(self.preview)
        prev_box.addStretch()

        self.font_combo = make_font_combo(self.tile.get("name_font", ""))
        self.font_combo.currentIndexChanged.connect(lambda _: self.changed())

        self.size = int(self.tile.get("name_size", 0))  # 0 = auto
        self.slider = QSlider(Qt.Horizontal)
        self.slider.setRange(NAME_MIN, NAME_MAX)
        self.slider.valueChanged.connect(self.set_size)
        self.size_lbl = QLabel()
        self.size_lbl.setMinimumWidth(48)
        b_auto_size = QPushButton("Auto")
        b_auto_size.clicked.connect(lambda: self.set_size(0))
        srow = QHBoxLayout()
        srow.setSpacing(6)
        srow.addWidget(self.slider, 1)
        srow.addWidget(self.size_lbl)
        srow.addWidget(b_auto_size)

        self.align = self.tile.get("name_align", "auto")
        self.align_btns = {}
        grid = QGridLayout()
        grid.setSpacing(4)
        for r, row in enumerate(ALIGN_GRID):
            for c, code in enumerate(row):
                b = QPushButton(ALIGN_ARROWS[code])
                b.setFixedSize(40, 34)
                b.setStyleSheet("QPushButton { padding: 0; font-size: 12pt; }")
                self.align_btns[code] = b
                grid.addWidget(b, r, c)
        self.align_btns["auto"] = QPushButton("Auto (bottom left)")
        grid.addWidget(self.align_btns["auto"], 3, 0, 1, 3)
        grid.setColumnStretch(3, 1)
        for code, b in self.align_btns.items():
            b.setCheckable(True)
            b.clicked.connect(lambda _=False, code=code: self.set_align(code))

        ctrl = QVBoxLayout()
        ctrl.setSpacing(8)
        ctrl.addWidget(QLabel("Font (type to search)"))
        b_auto_font = QPushButton("Auto")
        b_auto_font.clicked.connect(lambda: self.font_combo.setCurrentIndex(0))  # default font
        frow = QHBoxLayout()
        frow.setSpacing(6)
        frow.addWidget(self.font_combo, 1)
        frow.addWidget(b_auto_font)
        ctrl.addLayout(frow)
        ctrl.addWidget(QLabel("Font size (pt)"))
        ctrl.addLayout(srow)
        ctrl.addWidget(QLabel("Alignment"))
        ctrl.addLayout(grid)
        if self.tile.get("size") == "small" or not self.tile.get("show_name", True):
            note = QLabel("The name is hidden on this tile (small size or “Show tile name” is off).")
            note.setWordWrap(True)
            note.setStyleSheet("color: #8a8a8a;")
            ctrl.addWidget(note)
        ctrl.addStretch()

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Apply")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        top = QHBoxLayout()
        top.setSpacing(24)
        top.addLayout(prev_box)
        top.addLayout(ctrl, 1)
        root = QVBoxLayout(self)
        root.addLayout(top, 1)
        root.addWidget(bb)
        self.setMinimumWidth(max(620, w + 380))
        for b in self.findChildren(QPushButton):  # Enter in the font field must not close the dialog
            b.setAutoDefault(False)
            b.setDefault(False)
        self.changed()

    def set_size(self, v):
        self.size = v
        self.changed()

    def set_align(self, code):
        self.align = code
        self.changed()

    def changed(self):
        self.tile.update(name_size=self.size, name_align=self.align,
                         name_font=self.font_combo.currentData() or "")
        self.slider.blockSignals(True)
        self.slider.setValue(self.size or 11)
        self.slider.blockSignals(False)
        self.size_lbl.setText(f"{self.size} pt" if self.size else "auto")
        for code, b in self.align_btns.items():
            b.setChecked(code == self.align)
        self.preview.reload(self.tile)

    def values(self) -> dict:
        return {"name_size": self.size, "name_align": self.align,
                "name_font": self.font_combo.currentData() or ""}


ICON_DROP_EXT = (".png", ".svg", ".jpg", ".jpeg", ".ico", ".webp", ".bmp")


class ItemIconDialog(FitDialog):
    """Wybór ikony skrótu: systemowa, wbudowane foldery (kolorowalne) albo własny plik (kolorowalny)."""

    def __init__(self, item: dict, parent=None, title="Change shortcut icon", subject="Shortcut",
                 default_label="System (default)", default_icon=None,
                 default_hint="The system icon has no color settings."):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.default_icon, self.default_hint = default_icon, default_hint
        self.setMinimumSize(660, 600)
        self.item = item
        self.image = item.get("image") or ""
        self.tint = item.get("tint") or ""
        if item.get("builtin") in BUILTIN_IDS:
            self.sel = item["builtin"]
        elif resolve_icon(self.image):
            self.sel = "custom"
        else:
            self.sel = "system"

        self.gallery = QListWidget()
        self.gallery.setViewMode(QListWidget.IconMode)
        self.gallery.setIconSize(QSize(64, 64))
        self.gallery.setGridSize(QSize(112, 104))
        self.gallery.setSpacing(4)
        self.gallery.setMovement(QListWidget.Static)
        self.gallery.setResizeMode(QListWidget.Adjust)
        self.gallery.setWordWrap(True)
        self.gallery.setMinimumHeight(250)
        # drops go to the dialog itself, so the whole window is one drop target
        self.gallery.setAcceptDrops(False)
        self.gallery.viewport().setAcceptDrops(False)
        self.setAcceptDrops(True)
        self.cells = {}
        for key, label in ([("system", default_label)] + BUILTIN_ICONS
                           + [("custom", ""), ("browse", "Custom file…")]):  # chosen file, "+"
            li = QListWidgetItem(label)
            li.setData(Qt.UserRole, key)
            li.setTextAlignment(Qt.AlignHCenter | Qt.AlignTop)
            self.gallery.addItem(li)
            self.cells[key] = li
        self.gallery.itemClicked.connect(self.on_click)

        self.file_lbl = QLabel()
        self.file_lbl.setStyleSheet("color: #8a8a8a;")
        b_file = QPushButton("Choose file (PNG / SVG)…")
        b_file.clicked.connect(self.pick_file)

        # kolor: paleta + własny
        sw = QHBoxLayout()
        sw.setSpacing(4)
        self.swatches = {}
        for nm, hx in PALETTE:
            b = QPushButton()
            b.setFixedSize(26, 26)
            b.setToolTip(nm)
            b.setCursor(Qt.PointingHandCursor)
            b.clicked.connect(lambda _=False, hx=hx: self.set_tint(hx))
            sw.addWidget(b)
            self.swatches[hx] = b
        sw.addStretch()
        b_custom = QPushButton("Custom color…")
        b_custom.clicked.connect(self.pick_custom)
        b_none = QPushButton("No color")
        b_none.clicked.connect(lambda: self.set_tint(""))
        self.color_widgets = list(self.swatches.values()) + [b_custom, b_none]

        crow = QHBoxLayout()
        crow.setSpacing(6)
        crow.addWidget(b_custom)
        crow.addWidget(b_none)
        crow.addStretch()

        self.preview = QLabel()
        self.preview.setFixedSize(84, 84)
        self.preview.setAlignment(Qt.AlignCenter)
        self.preview.setStyleSheet("background: #1a1c23; border: 1px solid #3f3f46;")
        self.hint = QLabel()
        self.hint.setWordWrap(True)
        self.hint.setStyleSheet("color: #8a8a8a;")

        left = QVBoxLayout()
        left.setSpacing(8)
        frow = QHBoxLayout()
        frow.setSpacing(6)
        frow.addWidget(b_file)
        frow.addWidget(self.file_lbl, 1)
        left.addLayout(frow)
        left.addWidget(QLabel("Icon color"))
        left.addLayout(sw)
        left.addLayout(crow)
        left.addWidget(self.hint)
        bottom = QHBoxLayout()
        bottom.setSpacing(16)
        bottom.addLayout(left, 1)
        pv = QVBoxLayout()
        pv.addWidget(QLabel("Preview"))
        pv.addWidget(self.preview)
        pv.addStretch()
        bottom.addLayout(pv)

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Apply")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        root = QVBoxLayout(self)
        root.setSpacing(12)
        root.addWidget(QLabel(f"{subject}: {item.get('name', '')}"))
        root.addWidget(self.gallery, 1)
        root.addLayout(bottom)
        root.addWidget(bb)
        self.refresh()

    # --- ikony komórek
    def _system_icon(self):
        if self.default_icon is not None:
            return self.default_icon
        base = dict(self.item)
        base.update(builtin="", image="", tint="")
        return item_icon(base)

    def _pixmap_for(self, key, size=128):
        if key == "system":
            return self._system_icon().pixmap(QSize(size, size))
        if key in BUILTIN_IDS:
            return builtin_pixmap(key, self.tint or DEFAULT_FOLDER_COLOR)
        path = resolve_icon(self.image) if key == "custom" else None
        if path:
            try:
                pm = custom_pixmap(path, self.tint, int(os.path.getmtime(path)))
            except OSError:
                pm = None
            if pm is not None:
                return pm
        pm = QPixmap(size, size)  # „Custom file…” – plus
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        p.setPen(QPen(QColor(170, 170, 170), 5))
        p.drawLine(size // 2 - 22, size // 2, size // 2 + 22, size // 2)
        p.drawLine(size // 2, size // 2 - 22, size // 2, size // 2 + 22)
        p.end()
        return pm

    def refresh(self):
        for key, li in self.cells.items():
            li.setIcon(QIcon(self._pixmap_for(key)))
        chosen = bool(resolve_icon(self.image))
        self.cells["custom"].setText(os.path.basename(self.image) if chosen else "")
        self.cells["custom"].setHidden(not chosen)  # "+" stays right after it
        self.gallery.blockSignals(True)
        self.gallery.setCurrentItem(self.cells[self.sel])
        self.gallery.blockSignals(False)
        tintable = self.sel != "system"
        for wdg in self.color_widgets:
            wdg.setEnabled(tintable)
        cur = QColor(self.tint).name() if self.tint else ""
        for hx, b in self.swatches.items():
            sel = bool(cur) and QColor(hx).name() == cur
            b.setStyleSheet(f"QPushButton {{ background: {hx}; padding: 0; "
                            f"border: {'3px solid #ffffff' if sel else '1px solid #00000060'}; }}")
        self.file_lbl.setText(os.path.basename(self.image) if resolve_icon(self.image)
                              else "no file – or drag one into this window")
        pm = self._pixmap_for(self.sel)
        self.preview.setPixmap(pm.scaled(64, 64, Qt.KeepAspectRatio, Qt.SmoothTransformation))
        self.hint.setText({
            True: self.default_hint,
            False: "Tinting turns the icon into a single-color silhouette – for custom "
                   "files it works best with transparent backgrounds."}[self.sel == "system"])

    # --- akcje
    def on_click(self, li):
        key = li.data(Qt.UserRole)
        if key == "browse":
            self.pick_file()
            return
        self.sel = key
        self.refresh()

    def pick_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Choose icon", "",
            "Images (*.png *.svg *.jpg *.jpeg *.ico *.webp *.bmp);;All files (*)")
        if not path:
            self.refresh()
            return
        self.use_file(path)

    def use_file(self, path):
        if load_tile_pixmap(path, 64) is None:
            QMessageBox.warning(self, "Icon", "Could not load this image.")
            self.refresh()
            return
        self.image = path
        self.sel = "custom"
        self.refresh()

    # --- drag & drop
    @staticmethod
    def _dropped_icon(mime):
        """First dragged local image file, or None."""
        for u in mime.urls():
            path = u.toLocalFile() if u.isLocalFile() else ""
            if path.lower().endswith(ICON_DROP_EXT) and os.path.isfile(path):
                return path
        return None

    def _mark_drop(self, on):
        self.gallery.setStyleSheet("QListWidget { border: 2px dashed #8f9cff; }" if on else "")

    def dragEnterEvent(self, e):
        # CopyAction: the source file must never be moved away
        if self._dropped_icon(e.mimeData()) and e.possibleActions() & Qt.CopyAction:
            e.setDropAction(Qt.CopyAction)
            e.accept()
            self._mark_drop(True)

    def dragMoveEvent(self, e):
        e.setDropAction(Qt.CopyAction)
        e.accept()

    def dragLeaveEvent(self, e):
        self._mark_drop(False)

    def dropEvent(self, e):
        self._mark_drop(False)
        path = self._dropped_icon(e.mimeData())
        if not path:
            return
        e.setDropAction(Qt.CopyAction)
        e.accept()
        # deferred, so a warning box doesn't block the program the file was dragged from
        QTimer.singleShot(0, lambda: self.use_file(path))

    def set_tint(self, hx):
        self.tint = QColor(hx).name() if hx else ""
        self.refresh()

    def pick_custom(self):
        c = QColorDialog.getColor(QColor(self.tint or DEFAULT_FOLDER_COLOR), self, "Icon color")
        if c.isValid():
            self.set_tint(c.name())

    def values(self) -> dict:
        if self.sel in BUILTIN_IDS:
            return {"builtin": self.sel, "image": "", "tint": self.tint}
        if self.sel == "custom" and resolve_icon(self.image):
            return {"builtin": "", "image": self.image, "tint": self.tint}
        return {"builtin": "", "image": "", "tint": ""}


def tile_auto_icon(tile: dict) -> QIcon:
    """What the tile shows without its own icon: first shortcut's icon, otherwise a letter."""
    if tile["items"]:
        return item_icon(tile["items"][0])
    pm = QPixmap(128, 128)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    f = p.font()
    f.setPixelSize(100)
    p.setFont(f)
    p.setPen(QColor("#eceef4"))
    p.drawText(pm.rect(), Qt.AlignCenter, (tile["name"].strip()[:1] or "?").upper())
    p.end()
    return QIcon(pm)


def choose_tile_icon(parent, tile: dict):
    """Same gallery as for shortcuts. Returns {"builtin", "image", "tint"} or None on Cancel."""
    probe = {"name": tile["name"], "image": tile.get("icon", ""),
             "builtin": tile.get("icon_builtin", ""), "tint": tile.get("icon_tint") or ""}
    dlg = ItemIconDialog(probe, parent, title="Change tile icon", subject="Tile",
                         default_label="Auto (default)", default_icon=tile_auto_icon(tile),
                         default_hint="The automatic icon has no color settings.")
    return dlg.values() if dlg.exec() == QDialog.Accepted else None


def tab_icon(tab: dict) -> QIcon:
    if tab.get("builtin") in BUILTIN_IDS:
        return QIcon(builtin_pixmap(tab["builtin"], tab.get("tint") or DEFAULT_FOLDER_COLOR))
    img = resolve_icon(tab.get("image"))
    if img:
        try:
            pm = custom_pixmap(img, tab.get("tint") or "", int(os.path.getmtime(img)))
        except OSError:
            pm = None
        if pm is not None:
            return QIcon(pm)
    return tile_auto_icon({"items": [], "name": tab.get("name", "")})


class Align3(QWidget):
    """Left / center / right choice."""
    changed = Signal()

    def __init__(self, value="c"):
        super().__init__()
        self.value = value if value in ("l", "c", "r") else "c"
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(4)
        self.btns = {}
        for code in ("l", "c", "r"):
            b = QPushButton(ALIGN_ARROWS[code])
            b.setCheckable(True)
            b.setAutoDefault(False)
            b.setFixedSize(40, 32)
            b.setStyleSheet("QPushButton { padding: 0; font-size: 12pt; }")
            b.clicked.connect(lambda _=False, c=code: self.set(c))
            lay.addWidget(b)
            self.btns[code] = b
        lay.addStretch()
        self.sync()

    def sync(self):
        for code, b in self.btns.items():
            b.setChecked(code == self.value)

    def set(self, code):
        self.value = code
        self.sync()
        self.changed.emit()


class AutoSlider(QWidget):
    """Slider with an "Auto" button; value() == 0 means automatic."""
    changed = Signal()

    def __init__(self, lo, hi, value, default, unit):
        super().__init__()
        self.v, self.default, self.unit = value or 0, default, unit
        self.slider = QSlider(Qt.Horizontal)
        self.slider.setRange(lo, hi)
        self.slider.setValue(self.v or default)
        self.lbl = QLabel()
        self.lbl.setMinimumWidth(52)
        b = QPushButton("Auto")
        b.setAutoDefault(False)
        lay = QHBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        lay.setSpacing(6)
        lay.addWidget(self.slider, 1)
        lay.addWidget(self.lbl)
        lay.addWidget(b)
        self.slider.valueChanged.connect(self._moved)
        b.clicked.connect(self._auto)
        self._show()

    def _show(self):
        self.lbl.setText(f"{self.v} {self.unit}" if self.v else "auto")

    def _moved(self, x):
        self.v = x
        self._show()
        self.changed.emit()

    def _auto(self):
        self.v = 0
        self.slider.blockSignals(True)
        self.slider.setValue(self.default)
        self.slider.blockSignals(False)
        self._show()
        self.changed.emit()


class TabPreview(QWidget):
    """Shows the tab as inactive and as active, drawn by the same code as the rail."""

    def __init__(self):
        super().__init__()
        self.tab = {}

    def set_tab(self, tab):
        self.tab = tab
        self.setFixedSize(236, rail_cell_height(tab.get("name"), tab, self.font()) + 8)
        self.update()

    def paintEvent(self, _):
        p = QPainter(self)
        h = self.height() - 8
        text, icon = self.tab.get("name") or "Tab", tab_icon(self.tab)

        def draw(q, rect):
            icon.paint(q, rect, Qt.AlignCenter, QIcon.Normal)
        p.fillRect(0, 0, 90, self.height(), QColor(RAIL_BG))
        p.save()
        p.translate(6, 4)
        rail_cell(p, QRect(0, 0, RAIL_CELL_W, h), text, "tab", False, False, draw, self.tab)
        p.restore()
        p.fillRect(106, 0, 84, self.height(), QColor(RAIL_BG))
        p.fillRect(190, 0, self.width() - 190, self.height(), QColor(PANEL_BG))
        p.fillRect(QRect(189, 0, 1, self.height()), QColor(RAIL_LINE))
        p.save()
        p.translate(112, 4)
        rail_cell(p, QRect(0, 0, RAIL_CELL_W, h), text, "tab", True, False, draw, self.tab)
        p.restore()


class TabDialog(FitDialog):
    """Name, icon and text look of a tab, with a live preview."""

    def __init__(self, tab: dict, parent=None, new=False):
        super().__init__(parent)
        self.setWindowTitle("New tab" if new else "Edit tab")
        self.setMinimumWidth(520)
        self.tab = dict(tab)
        t = self.tab
        self.name_edit = QLineEdit(t["name"] if not new else "")
        self.name_edit.setPlaceholderText("Tab name")
        self.preview = TabPreview()
        self.icon_prev = QLabel()
        self.icon_prev.setFixedSize(56, 56)
        self.icon_prev.setAlignment(Qt.AlignCenter)
        self.icon_prev.setStyleSheet("background: #1a1c23; border: 1px solid #333846; border-radius: 8px;")
        b_icon = QPushButton("Choose icon…")
        b_icon.setToolTip("System / built-in / own file, with color")
        b_icon.clicked.connect(self.pick_icon)
        irow = QHBoxLayout()
        irow.setSpacing(8)
        irow.addWidget(self.icon_prev)
        irow.addWidget(b_icon)
        irow.addStretch()
        self.isize = AutoSlider(TAB_ICON_MIN, TAB_ICON_MAX, t.get("icon_size", 0), 28, "px")
        self.ialign = Align3(t.get("icon_align", "c"))
        self.cb_name = QCheckBox("Show tab name")
        self.cb_name.setChecked(bool(t.get("show_name", True)))
        self.color_pick = OptionalColor("Text color:", t.get("name_color", ""), lambda: "#8f96ab", "Tab text color")
        self.font_combo = make_font_combo(t.get("name_font", ""))
        b_font = QPushButton("Auto")
        b_font.clicked.connect(lambda: self.font_combo.setCurrentIndex(0))
        frow = QHBoxLayout()
        frow.setSpacing(6)
        frow.addWidget(self.font_combo, 1)
        frow.addWidget(b_font)
        self.nsize = AutoSlider(TAB_TEXT_MIN, TAB_TEXT_MAX, t.get("name_size", 0), 8, "pt")
        self.nalign = Align3(t.get("name_align", "c"))

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Save")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        def head(text):
            lbl = QLabel(text)
            lbl.setStyleSheet("color: #8f9cff; font-weight: 600; padding-top: 6px;")
            return lbl

        lay = QVBoxLayout(self)
        lay.setContentsMargins(20, 18, 20, 18)
        lay.setSpacing(8)
        lay.addWidget(QLabel("Name"))
        lay.addWidget(self.name_edit)
        lay.addWidget(QLabel("Preview (inactive / active)"))
        lay.addWidget(self.preview)
        lay.addWidget(head("Icon"))
        lay.addLayout(irow)
        lay.addWidget(QLabel("Icon size"))
        lay.addWidget(self.isize)
        lay.addWidget(QLabel("Icon alignment"))
        lay.addWidget(self.ialign)
        lay.addWidget(head("Text"))
        lay.addWidget(self.cb_name)
        lay.addWidget(self.color_pick)
        lay.addWidget(QLabel("Font (type to search)"))
        lay.addLayout(frow)
        lay.addWidget(QLabel("Font size"))
        lay.addWidget(self.nsize)
        lay.addWidget(QLabel("Text alignment"))
        lay.addWidget(self.nalign)
        lay.addStretch()
        lay.addWidget(bb)

        self.name_edit.textChanged.connect(self.update_preview)
        for sig in (self.isize.changed, self.ialign.changed, self.color_pick.changed,
                    self.nsize.changed, self.nalign.changed):
            sig.connect(self.update_preview)
        self.cb_name.toggled.connect(self.update_preview)
        self.font_combo.currentIndexChanged.connect(self.update_preview)
        for b in self.findChildren(QPushButton):  # Enter in a field must not close the dialog
            b.setAutoDefault(False)
            b.setDefault(False)
        self.update_preview()
        self.name_edit.setFocus()

    def style_fields(self) -> dict:
        return {"icon_size": self.isize.v, "icon_align": self.ialign.value,
                "show_name": self.cb_name.isChecked(), "name_color": self.color_pick.value,
                "name_font": self.font_combo.currentData() or "", "name_size": self.nsize.v,
                "name_align": self.nalign.value}

    def _probe(self):
        return dict(self.tab, name=self.name_edit.text().strip() or "Tab", **self.style_fields())

    def update_preview(self, *_):
        probe = self._probe()
        self.icon_prev.setPixmap(tab_icon(probe).pixmap(QSize(40, 40)))
        self.preview.set_tab(probe)

    def pick_icon(self):
        probe = self._probe()
        dlg = ItemIconDialog(probe, self, title="Change tab icon", subject="Tab",
                             default_label="Auto (letter)", default_icon=tile_auto_icon({"items": [], "name": probe["name"]}),
                             default_hint="The automatic icon has no color settings.")
        if dlg.exec() == QDialog.Accepted:
            self.tab.update(dlg.values())
            self.update_preview()

    def accept(self):
        self.tab["name"] = self.name_edit.text().strip() or "Tab"
        self.tab.update(self.style_fields())
        img = self.tab.get("image") or ""
        if img and Path(img).is_absolute() and Path(img).is_file():
            if Path(img).parent == icons_dir():
                self.tab["image"] = Path(img).name
            else:
                self.tab["image"] = import_icon(img, self.tab["id"])
        super().accept()

    def result_tab(self):
        return self.tab


class PathDelegate(QStyledItemDelegate):
    """Shortcut list row drawn as two columns: name on the left, wrapped path on the right."""
    PAD, ICON, GAP = 8, 24, 16

    def _layout(self, index, width):
        fm = self.parent().fontMetrics()
        left = self.PAD * 2 + self.ICON
        name_w = int((width - left) * 0.38)
        path_w = max(50, width - left - name_w - self.GAP - self.PAD)
        h = max(fm.boundingRect(QRect(0, 0, w, 10000), Qt.TextWordWrap, text or "").height()
                for w, text in ((name_w, index.data()), (path_w, index.data(Qt.UserRole))))
        return left, name_w, path_w, max(h, self.ICON)

    def sizeHint(self, option, index):
        width = self.parent().viewport().width() - 2
        return QSize(width, self._layout(index, width)[3] + 2 * self.PAD)

    def paint(self, p, option, index):
        opt = QStyleOptionViewItem(option)
        self.initStyleOption(opt, index)
        icon, opt.text, opt.icon = QIcon(opt.icon), "", QIcon()
        opt.widget.style().drawControl(QStyle.CE_ItemViewItem, opt, p, opt.widget)
        r = option.rect
        left, name_w, path_w, h = self._layout(index, r.width())
        y = r.y() + self.PAD
        icon.paint(p, QRect(r.x() + self.PAD, y + (h - self.ICON) // 2, self.ICON, self.ICON))
        p.save()
        p.setClipRect(r)
        p.setPen(QColor("#eceef4"))
        p.drawText(QRect(r.x() + left, y, name_w, h), Qt.TextWordWrap | Qt.AlignVCenter, index.data())
        p.setPen(QColor("#a3a9ba"))
        p.drawText(QRect(r.x() + left + name_w + self.GAP, y, path_w, h),
                   Qt.TextWordWrap | Qt.AlignVCenter, index.data(Qt.UserRole) or "")
        p.restore()


class FolderTabBar(QTabBar):
    """Rounded-top tabs with line icons; the active one shares the panel color and opens into it."""
    H, GAP = 44, 8

    def __init__(self):
        super().__init__()
        self.setDrawBase(False)
        self.setExpanding(False)
        self.setCursor(Qt.PointingHandCursor)
        self.setAttribute(Qt.WA_Hover)

    def tabSizeHint(self, i):
        return QSize(self.fontMetrics().horizontalAdvance(self.tabText(i)) + 82 + self.GAP, self.H)

    @staticmethod
    def _icon(p, i, x, y):
        """16x16 line icon: 0 = sliders, 1 = link arrow."""
        if i == 0:
            for dy, knob in ((3, 11), (8, 5), (13, 10)):
                p.drawLine(QPoint(x, y + dy), QPoint(x + 16, y + dy))
                p.drawEllipse(QPoint(x + knob, y + dy), 2, 2)
        else:
            path = QPainterPath()
            path.moveTo(x + 7, y + 3)
            path.lineTo(x + 2, y + 3)
            path.lineTo(x + 2, y + 14)
            path.lineTo(x + 13, y + 14)
            path.lineTo(x + 13, y + 9)
            path.moveTo(x + 7, y + 9)
            path.lineTo(x + 15, y + 1)
            path.moveTo(x + 10, y + 1)
            path.lineTo(x + 15, y + 1)
            path.lineTo(x + 15, y + 6)
            p.drawPath(path)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        line = QColor("#333846")
        hover = self.tabAt(self.mapFromGlobal(QCursor.pos()))
        for i in range(self.count()):
            r = QRectF(self.tabRect(i)).adjusted(0.5, 2.5, -self.GAP - 0.5, -3)
            active, k = i == self.currentIndex(), 10
            path = QPainterPath()
            path.moveTo(r.left(), r.bottom())
            path.lineTo(r.left(), r.top() + k)
            path.quadTo(r.left(), r.top(), r.left() + k, r.top())
            path.lineTo(r.right() - k, r.top())
            path.quadTo(r.right(), r.top(), r.right(), r.top() + k)
            path.lineTo(r.right(), r.bottom())
            fill = "#1a1c23" if active else ("#171920" if i == hover else "#0e0f14")
            p.fillPath(path, QColor(fill))
            if active:  # covers the panel border under the tab
                p.fillRect(QRectF(r.left() + 0.5, r.bottom() - 1, r.width() - 1, self.height() - r.bottom() + 1),
                           QColor(fill))
            p.setBrush(Qt.NoBrush)
            p.setPen(QPen(line, 1))
            p.drawPath(path)
            color = QColor("#8f9cff" if active or i == hover else "#6f78b8")
            p.setPen(QPen(color, 1.6, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            x = int(r.left()) + 20
            self._icon(p, i, x, int(r.center().y()) - 8)
            p.drawText(QRectF(x + 28, r.top(), r.right() - x - 28, r.height()),
                       Qt.AlignLeft | Qt.AlignVCenter, self.tabText(i))


class TileDialog(FitDialog):
    def __init__(self, tile: dict, parent=None, new=False):
        super().__init__(parent)
        self.setWindowTitle("New tile" if new else "Edit tile")
        self.setMinimumSize(600, 360)
        self.resize(860, 920)
        self.setAcceptDrops(True)
        self.tile = copy.deepcopy(tile)
        self.color = QColor(self.tile["color"]).name()
        self.icon = self.tile.get("icon", "")
        self.icon_pending = None
        self.icon_builtin = self.tile.get("icon_builtin", "")
        self.icon_fields = {k: self.tile.get(k) for k in
                            ("icon_mode", "icon_scale", "icon_align", "show_name", "icon_tint")}

        self.size_combo = QComboBox()
        self.size_combo.setItemDelegate(QStyledItemDelegate(self.size_combo))  # enables ::item styles
        for key, label in SIZE_LABELS:
            self.size_combo.addItem(label, key)
        self.size_combo.setCurrentIndex(max(0, self.size_combo.findData(self.tile.get("size", "medium"))))

        self.name_edit = QLineEdit(self.tile["name"])
        self.name_edit.selectAll()

        # --- kolory
        self.swatches = {}
        sw = QGridLayout()
        sw.setSpacing(4)
        for i, (nm, hx) in enumerate(PALETTE):
            b = QPushButton()
            b.setFixedSize(32, 32)
            b.setToolTip(nm)
            b.setCursor(Qt.PointingHandCursor)
            b.clicked.connect(lambda _=False, hx=hx: self.set_color(hx))
            sw.addWidget(b, i // 6, i % 6)
            self.swatches[hx] = b
        sw.setColumnStretch(6, 1)
        self.preview = QLabel()
        self.preview.setFixedSize(100, 32)
        self.preview.setAlignment(Qt.AlignCenter)
        custom = QPushButton("Custom color…")
        custom.clicked.connect(self.pick_custom)
        prow = QHBoxLayout()
        prow.setSpacing(6)
        prow.addWidget(self.preview)
        prow.addWidget(custom)
        prow.addStretch()
        cbox = QVBoxLayout()
        cbox.setSpacing(6)
        cbox.addLayout(sw)
        cbox.addLayout(prow)
        self.name_pick = OptionalColor("Tile text color:", self.tile.get("name_color", ""),
                                       self._auto_name_color, "Tile text color")
        nrow = QHBoxLayout()
        nrow.addWidget(self.name_pick)
        self.name_fields = {k: self.tile.get(k) or d for k, d in (("name_size", 0), ("name_align", "auto"), ("name_font", ""))}
        b_text = QPushButton("Text layout…")
        b_text.clicked.connect(self.edit_text_layout)
        nrow.addWidget(b_text)
        nrow.addStretch()
        cbox.addLayout(nrow)

        # --- tryb
        self.rb_single = QRadioButton("Single click – opens the shortcut right away")
        self.rb_list = QRadioButton("Click – shows a list of shortcuts")
        (self.rb_single if self.tile["mode"] == "single" else self.rb_list).setChecked(True)
        self.rb_single.toggled.connect(self.update_hint)
        # kolory listy rozwijanej (pasek zaznaczenia, tło, czcionka)
        self.bar_pick = OptionalColor("List highlight:", self.tile.get("list_color", ""),
                                      lambda: self.color, "List highlight color")
        self.bg_pick = OptionalColor("List background:", self.tile.get("list_bg", ""),
                                     lambda: "#1a1c23", "List background")
        self.text_pick = OptionalColor("List text:", self.tile.get("list_text", ""),
                                       self._auto_list_text, "List text color")
        self.hover_pick = OptionalColor("List hover text:", self.tile.get("list_hover_text", ""),
                                        self._auto_hover_text, "List hover text color")
        self.bg_pick.changed.connect(self.text_pick.refresh)
        self.bar_pick.changed.connect(self.hover_pick.refresh)
        row_l1 = QHBoxLayout()
        row_l1.setSpacing(6)
        row_l1.addWidget(self.bar_pick)
        row_l1.addSpacing(14)
        row_l1.addWidget(self.bg_pick)
        row_l1.addStretch()
        row_l2 = QHBoxLayout()
        row_l2.addWidget(self.text_pick)
        row_l2.addSpacing(14)
        row_l2.addWidget(self.hover_pick)
        row_l2.addStretch()
        self._list_widgets = [self.bar_pick, self.bg_pick, self.text_pick, self.hover_pick]
        self._list_labels = []

        self.list_font = make_font_combo(self.tile.get("list_font", ""))
        self.list_font.setMinimumWidth(200)
        self.list_size = QSpinBox()
        self.list_size.setRange(NAME_MIN - 1, LIST_MAX)  # the lowest value stands for "Auto"
        self.list_size.setSpecialValueText("Auto")
        self.list_size.setSuffix(" pt")
        self.list_size.setValue(self.tile.get("list_size") or NAME_MIN - 1)
        b_font_auto = QPushButton("Auto")
        b_font_auto.clicked.connect(lambda: self.list_font.setCurrentIndex(0))
        b_size_auto = QPushButton("Auto")
        b_size_auto.clicked.connect(lambda: self.list_size.setValue(self.list_size.minimum()))
        b_font_auto.ensurePolished()
        self.list_size.setFixedHeight(b_font_auto.sizeHint().height())  # level with its neighbours
        row_l3 = QHBoxLayout()
        row_l3.setSpacing(6)
        row_l3.addWidget(QLabel("List font:"))
        row_l3.addWidget(self.list_font)
        row_l3.addWidget(b_font_auto)
        row_l3.addSpacing(14)
        row_l3.addWidget(QLabel("Size:"))
        row_l3.addWidget(self.list_size)
        row_l3.addWidget(b_size_auto)
        row_l3.addStretch()
        self._list_widgets += [self.list_font, b_font_auto, self.list_size, b_size_auto]

        self.cb_path = QCheckBox("Show paths in the tile menu")
        self.cb_path.setChecked(self.tile.get("show_path", False))
        self._list_widgets.append(self.cb_path)

        self.cb_full = QCheckBox("Show full paths (wrapped)")
        self.cb_full.setChecked(self.tile.get("full_path", False))
        self.cb_path.toggled.connect(self.update_hint)

        mbox = QVBoxLayout()
        mbox.setSpacing(6)
        mbox.addWidget(self.rb_single)
        mbox.addWidget(self.rb_list)
        mbox.addLayout(row_l1)
        mbox.addLayout(row_l2)
        mbox.addLayout(row_l3)
        mbox.addWidget(self.cb_path)
        mbox.addWidget(self.cb_full)

        self.icon_prev = QLabel()
        self.icon_prev.setFixedSize(56, 56)
        self.icon_prev.setAlignment(Qt.AlignCenter)
        b_icon = QPushButton("Choose icon…")
        b_icon.clicked.connect(self.pick_icon)
        b_icon_clear = QPushButton("Default")
        b_icon_clear.clicked.connect(self.clear_icon)
        self.b_layout = QPushButton("Icon layout…")
        self.b_layout.setToolTip("Icon size, fill and alignment")
        self.b_layout.clicked.connect(self.edit_icon_layout)
        irow = QHBoxLayout()
        irow.setSpacing(6)
        irow.addWidget(self.icon_prev)
        irow.addWidget(b_icon)
        irow.addWidget(b_icon_clear)
        irow.addWidget(self.b_layout)
        irow.addStretch()

        form = QGridLayout()
        form.setVerticalSpacing(8)
        form.addWidget(QLabel("Name"), 0, 0, Qt.AlignTop)
        form.addWidget(self.name_edit, 0, 1)
        form.addWidget(QLabel("Color"), 1, 0, Qt.AlignTop)
        form.addLayout(cbox, 1, 1)
        form.addWidget(QLabel("Icon"), 2, 0, Qt.AlignTop)
        form.addLayout(irow, 2, 1)
        form.addWidget(QLabel("Size"), 3, 0)
        srow = QHBoxLayout()
        srow.addWidget(self.size_combo)
        srow.addStretch()
        form.addLayout(srow, 3, 1)
        form.addWidget(QLabel("Mode"), 4, 0, Qt.AlignTop)
        form.addLayout(mbox, 4, 1)
        form.setColumnStretch(1, 1)

        # --- lista skrótów
        self.listw = QListWidget()
        self.listw.setIconSize(QSize(24, 24))
        self.listw.setMinimumHeight(150)
        self.listw.setItemDelegate(PathDelegate(self.listw))
        self.listw.setTextElideMode(Qt.ElideNone)
        self.listw.setResizeMode(QListWidget.Adjust)
        self.listw.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.listw.itemDoubleClicked.connect(lambda _: self.rename_item())
        side = QVBoxLayout()
        add_btn = QPushButton("Add")
        add_btn.setProperty("dropdown", True)
        add_btn.setMinimumHeight(32)
        am = QMenu(add_btn)
        am.setToolTipsVisible(True)
        for entry in [
                ("File…", "Adds a regular file", self.add_files),
                ("Folder…", "Adds a regular folder", self.add_folder),
                ("Type / paste a path…", "The path may contain variables, e.g. %APPDATA% or ~",
                 self.type_path),
                None,
                ("From shortcut file – path only…",
                 "Reads .lnk (Windows) / .desktop (Kubuntu) / .url and keeps only the "
                 "target path – the shortcut file is not needed afterwards", self.path_from_shortcuts),
                ("Import shortcuts (with all parameters)…",
                 "Keeps arguments, working folder and command",
                 self.import_files),
                ("Import all shortcuts from a folder…", "Loads a whole folder of shortcuts",
                 self.import_folder)]:
            if entry is None:
                am.addSeparator()
                continue
            text, tip, slot = entry
            act = am.addAction(text)
            act.setToolTip(tip)
            act.triggered.connect(slot)
        add_btn.setMenu(am)
        side.addWidget(add_btn)
        for text, slot in [("Change path…", self.edit_path),
                           ("Rename…", self.rename_item),
                           ("Change icon", self.change_item_icon),
                           ("Remove", self.remove_item),
                           ("▲  Move up", lambda: self.move_item(-1)),
                           ("▼  Move down", lambda: self.move_item(1))]:
            b = QPushButton(text)
            b.setMinimumHeight(32)
            b.clicked.connect(slot)
            side.addWidget(b)
        side.addStretch()
        lrow = QHBoxLayout()
        lrow.addWidget(self.listw, 1)
        lrow.addLayout(side)

        self.hint = QLabel()
        self.hint.setWordWrap(True)
        self.hint.setStyleSheet("color: #8a8a8a;")

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Save")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        root = QVBoxLayout(self)
        root.setSpacing(12)
        tabs = QTabWidget()
        tabs.setTabBar(FolderTabBar())
        tabs.setStyleSheet("QTabWidget::pane { background: #1a1c23; border: 1px solid #333846; top: -3px; "
                           "border-radius: 10px; border-top-left-radius: 0; }")

        def add_tab(title):
            body = QWidget()
            lay = QVBoxLayout(body)
            lay.setContentsMargins(16, 18, 16, 12)
            lay.setSpacing(12)
            scroll = QScrollArea()
            scroll.setWidgetResizable(True)
            scroll.setFrameShape(QFrame.NoFrame)
            scroll.setWidget(body)
            scroll.viewport().setAutoFillBackground(False)  # let the panel color show through
            body.setAutoFillBackground(False)
            scroll.setStyleSheet("QScrollArea { background: transparent; }")
            tabs.addTab(scroll, title)
            return lay

        custom_tab = add_tab("Customize tile")
        custom_tab.addLayout(form)
        custom_tab.addStretch()
        items_tab = add_tab("Tile shortcuts")
        items_tab.addLayout(lrow, 1)
        items_tab.addWidget(self.hint)
        root.addWidget(tabs, 1)
        root.addWidget(bb)

        self.set_color(self.color)
        self.update_hint()
        self.refresh_list()

    # --- kolor
    def set_color(self, hx):
        self.color = QColor(hx).name()
        cur = self.color.lower()
        for sx, b in self.swatches.items():
            sel = QColor(sx).name().lower() == cur
            border = "3px solid #ffffff" if sel else "1px solid #00000060"
            b.setStyleSheet(f"QPushButton {{ background: {sx}; border: {border}; padding: 0; }}")
        fg = text_color_for(QColor(self.color)).name()
        self.preview.setStyleSheet(
            f"background: {self.color}; color: {fg}; border: 1px solid #555;")
        self.preview.setText(self.color.upper())
        self.icon_prev.setStyleSheet(f"background: {self.color}; border: 1px solid #555; color: {fg};")
        self.update_icon_preview()
        for pick in (self.bar_pick, self.name_pick, self.text_pick, self.hover_pick):
            pick.refresh()

    def _auto_name_color(self):
        return text_color_for(QColor(self.color)).name()

    def _auto_list_text(self):
        return text_color_for(QColor(self.bg_pick.value or "#1a1c23")).name()

    def _auto_hover_text(self):
        return text_color_for(QColor(self.bar_pick.value or self.color)).name()

    def update_icon_preview(self):
        src = self.icon_pending or self.icon
        tint = self.icon_fields.get("icon_tint")
        if self.icon_builtin:
            pm = builtin_pixmap(self.icon_builtin, tint or DEFAULT_FOLDER_COLOR)
        else:
            pm = tile_icon_pixmap(src, 128) if src else None
            if pm and tint:
                pm = tint_pixmap(pm, tint)
        self.b_layout.setEnabled(bool(pm))
        if pm:
            self.icon_prev.setPixmap(pm.scaled(44, 44, Qt.KeepAspectRatio, Qt.SmoothTransformation))
        else:
            self.icon_prev.setPixmap(QPixmap())
            self.icon_prev.setText("auto")

    def pick_icon(self):
        probe = dict(self.tile, name=self.name_edit.text().strip() or "Tile",
                     icon=self.icon_pending or self.icon, icon_builtin=self.icon_builtin,
                     icon_tint=self.icon_fields.get("icon_tint"))
        v = choose_tile_icon(self, probe)
        if v is None:
            return
        self.icon_builtin = v["builtin"]
        self.icon_fields["icon_tint"] = v["tint"]
        if v["image"] != self.icon:  # unchanged stored file stays as it is
            self.icon_pending = v["image"] or None
            if not v["image"]:
                self.icon = ""
        else:
            self.icon_pending = None
        self.update_icon_preview()

    def edit_icon_layout(self):
        src = self.icon_pending or self.icon
        if not src and not self.icon_builtin:
            return
        probe = copy.deepcopy(self.tile)
        probe["icon_builtin"] = self.icon_builtin
        probe.update(self.icon_fields)
        probe.update(self.name_fields, name_color=self.name_pick.value)
        probe.update(name=self.name_edit.text().strip() or "Tile", color=self.color,
                     size=self.size_combo.currentData() or "medium", icon=src,
                     mode="single" if self.rb_single.isChecked() else "list")
        store = getattr(self.parent(), "store", None)
        medium = store.settings if store else 160
        dlg = IconLayoutDialog(probe, medium, self)
        if dlg.exec() == QDialog.Accepted:
            self.icon_fields = dlg.values()
            self.update_icon_preview()

    def edit_text_layout(self):
        probe = copy.deepcopy(self.tile)
        probe["icon_builtin"] = self.icon_builtin
        probe.update({k: v for k, v in self.icon_fields.items() if v is not None})
        probe.update(self.name_fields, name=self.name_edit.text().strip() or "Tile", color=self.color,
                     name_color=self.name_pick.value, size=self.size_combo.currentData() or "medium",
                     icon=self.icon_pending or self.icon,
                     mode="single" if self.rb_single.isChecked() else "list")
        store = getattr(self.parent(), "store", None)
        medium = store.settings if store else 160
        dlg = TextLayoutDialog(probe, medium, self)
        if dlg.exec() == QDialog.Accepted:
            self.name_fields = dlg.values()

    def clear_icon(self):
        self.icon_pending = None
        self.icon = ""
        self.icon_builtin = ""
        self.icon_fields["icon_tint"] = ""
        self.update_icon_preview()

    def pick_custom(self):
        c = QColorDialog.getColor(QColor(self.color), self, "Custom tile color")
        if c.isValid():
            self.set_color(c.name())

    def update_hint(self):
        for wdg in self._list_widgets + self._list_labels:
            wdg.setEnabled(self.rb_list.isChecked())
        self.cb_full.setEnabled(self.rb_list.isChecked() and self.cb_path.isChecked())
        base = "You can also drag files, folders or shortcuts into this window."
        if self.rb_single.isChecked():
            self.hint.setText("Single mode opens the first shortcut in the list "
                              "(others are ignored). " + base)
        else:
            self.hint.setText("Clicking the tile shows a menu with these shortcuts. " + base)

    # --- lista
    def refresh_list(self, select=None):
        self.listw.clear()
        for it in self.tile["items"]:
            loc = it.get("target") or it.get("command") or it.get("origin") or ""
            # zero-width spaces let long paths break after separators
            shown = loc.replace("\\", "\\\u200b").replace("/", "/\u200b")
            li = QListWidgetItem(item_icon(it), it["name"])
            li.setData(Qt.UserRole, shown)
            li.setToolTip(loc)
            self.listw.addItem(li)
        if select is not None and 0 <= select < self.listw.count():
            self.listw.setCurrentRow(select)

    def add_files(self):
        files, _ = QFileDialog.getOpenFileNames(self, "Add file(s)")
        for f in files:
            self.tile["items"].append(path_item(f))
        self.refresh_list(len(self.tile["items"]) - 1)

    def add_folder(self):
        d = QFileDialog.getExistingDirectory(self, "Add folder")
        if d:
            self.tile["items"].append(path_item(d))
            self.refresh_list(len(self.tile["items"]) - 1)

    def import_files(self):
        files, _ = QFileDialog.getOpenFileNames(
            self, "Import shortcuts (.lnk / .desktop / .url)", "",
            "Shortcuts (*.lnk *.desktop *.url);;All files (*)")
        self.do_import([Path(f) for f in files])

    def import_folder(self):
        d = QFileDialog.getExistingDirectory(self, "Folder with shortcuts")
        if not d:
            return
        paths = sorted((p for p in Path(d).iterdir()
                        if p.is_file() and p.suffix.lower() in SHORTCUT_EXT),
                       key=lambda p: p.name.lower())
        if not paths:
            QMessageBox.information(self, "Import", "This folder has no shortcuts "
                                    "(.lnk / .desktop / .url).")
            return
        self.do_import(paths)

    def path_from_shortcuts(self):
        files, _ = QFileDialog.getOpenFileNames(
            self, "Choose a shortcut file (.lnk / .desktop / .url)", "",
            "Shortcuts (*.lnk *.desktop *.url);;All files (*)")
        if not files:
            return
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            items, skipped = path_only_items([Path(f) for f in files])
        finally:
            QApplication.restoreOverrideCursor()
        self.tile["items"].extend(items)
        self.refresh_list(len(self.tile["items"]) - 1)
        if skipped:
            QMessageBox.information(
                self, "Import", f"Could not read the path from {skipped} shortcut file(s)."
                + ("" if IS_WIN else "\n.lnk files can only be resolved on Windows."))

    def type_path(self):
        text, ok = ask_text(
            self, "Add path", "Path to a file or folder, or a URL (e.g. %APPDATA%\\Foo, ~/Documents):")
        text = text.strip().strip('"').strip("'") if ok else ""
        if not text:
            return
        if not URL_RE.match(text) and not os.path.exists(expand_path(text)):
            if QMessageBox.question(self, "Add path",
                                    f"Path does not exist:\n{text}\n\nAdd anyway?") != QMessageBox.Yes:
                return
        self.tile["items"].append(path_item(text))
        self.refresh_list(len(self.tile["items"]) - 1)

    def change_item_icon(self):
        row = self.listw.currentRow()
        if row < 0:
            QMessageBox.information(self, "Icon", "Select a shortcut in the list first.")
            return
        it = self.tile["items"][row]
        dlg = ItemIconDialog(it, self)
        if dlg.exec() == QDialog.Accepted:
            it.update(dlg.values())  # nowy plik zostanie skopiowany do folderu icons przy zapisie
            self.refresh_list(row)

    def edit_path(self):
        row = self.listw.currentRow()
        if row < 0:
            return
        it = self.tile["items"][row]
        key = "command" if it.get("command") else "target"
        text, ok = ask_text(
            self, "Change path", "Path (%VARIABLES% or ~ allowed):", text=it.get(key, ""))
        if ok and text.strip():
            it[key] = text.strip().strip('"')
            self.refresh_list(row)

    def do_import(self, paths):
        if not paths:
            return
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            items, skipped = parse_shortcuts(paths)
        finally:
            QApplication.restoreOverrideCursor()
        self.tile["items"].extend(items)
        self.refresh_list(len(self.tile["items"]) - 1)
        notes = []
        if skipped:
            notes.append(f"Skipped {skipped} unreadable shortcuts.")
        if not IS_WIN and any(p.suffix.lower() == ".lnk" for p in paths):
            notes.append("Outside Windows .lnk targets are not resolved – "
                         "the system will open them (if possible).")
        if notes:
            QMessageBox.information(self, "Import", "\n".join(notes))

    def rename_item(self):
        row = self.listw.currentRow()
        if row < 0:
            return
        it = self.tile["items"][row]
        text, ok = ask_text(self, "Rename shortcut", "Name:", text=it["name"])
        if ok and text.strip():
            it["name"] = text.strip()
            self.refresh_list(row)

    def remove_item(self):
        row = self.listw.currentRow()
        if row >= 0:
            del self.tile["items"][row]
            self.refresh_list(min(row, len(self.tile["items"]) - 1))

    def move_item(self, d):
        row = self.listw.currentRow()
        j = row + d
        items = self.tile["items"]
        if row >= 0 and 0 <= j < len(items):
            items[row], items[j] = items[j], items[row]
            self.refresh_list(j)

    # --- przeciąganie plików do okna
    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()

    def dropEvent(self, e):
        paths = [Path(u.toLocalFile()) for u in e.mimeData().urls() if u.isLocalFile()]
        shortcuts = [p for p in paths if p.is_file() and p.suffix.lower() in SHORTCUT_EXT]
        for p in paths:
            if p not in shortcuts:
                self.tile["items"].append(path_item(str(p)))
        self.refresh_list(len(self.tile["items"]) - 1)
        if shortcuts:
            self.do_import(shortcuts)

    def accept(self):
        self.tile["name"] = self.name_edit.text().strip() or "Tile"
        self.tile["color"] = QColor(self.color).name()
        self.tile["mode"] = "single" if self.rb_single.isChecked() else "list"
        self.tile["size"] = self.size_combo.currentData() or "medium"
        self.tile.update({k: v for k, v in self.icon_fields.items() if v is not None})
        self.tile["show_path"] = self.cb_path.isChecked()
        self.tile["full_path"] = self.cb_full.isChecked()
        self.tile["list_color"] = self.bar_pick.value
        self.tile["list_bg"] = self.bg_pick.value
        self.tile["list_text"] = self.text_pick.value
        self.tile["list_hover_text"] = self.hover_pick.value
        self.tile["list_font"] = self.list_font.currentData() or ""
        self.tile["list_size"] = self.list_size.value() if self.list_size.value() >= NAME_MIN else 0
        self.tile["name_color"] = self.name_pick.value
        self.tile.update(self.name_fields)
        for it in self.tile["items"]:  # własne ikony skrótów -> folder icons
            img = it.get("image") or ""
            if img and Path(img).is_absolute() and Path(img).is_file():
                if Path(img).parent == icons_dir():
                    it["image"] = Path(img).name
                else:
                    it["image"] = import_icon(img, self.tile["id"])
        self.tile["icon_builtin"] = self.icon_builtin
        if self.icon_pending:
            self.tile["icon"] = import_icon(self.icon_pending, self.tile["id"],
                                            self.tile.get("icon", ""))
        else:
            self.tile["icon"] = self.icon
        super().accept()

    def result_tile(self):
        return self.tile


class PathMenuRow(QWidget):
    """Menu row with the whole path wrapped; the menu itself still handles hover and clicks."""
    PATH_W = 460

    def __init__(self, menu, action, item, name_w, bar, fg, hover_fg):
        super().__init__(menu)
        self.menu, self.action, self.bar, self.fg = menu, action, bar, fg
        self.hover_fg = hover_fg
        self.setAttribute(Qt.WA_TransparentForMouseEvents)
        self.icon = item_icon(item)
        self.name = item["name"] or "(unnamed)"
        loc = item.get("target") or item.get("command") or item.get("origin") or ""
        self.path = loc.replace("\\", "\\\u200b").replace("/", "/\u200b")
        self.name_w = name_w
        self.ensurePolished()
        h = max(self.fontMetrics().boundingRect(QRect(0, 0, w, 10000), Qt.TextWordWrap, t).height()
                for w, t in ((name_w, self.name), (self.PATH_W, self.path)))
        self.setFixedSize(52 + name_w + 20 + self.PATH_W + 14, max(28, h) + 16)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        color = QColor(self.fg)
        if self.menu.activeAction() is self.action or self.menu.activeAction() == self.action:
            p.setPen(Qt.NoPen)
            p.setBrush(self.bar)
            p.drawRoundedRect(QRectF(self.rect()).adjusted(4, 1, -4, -1), 6, 6)
            color = QColor(self.hover_fg)
        h = self.height()
        self.icon.paint(p, QRect(12, (h - 28) // 2, 28, 28))
        p.setPen(color)
        flags = Qt.TextWordWrap | Qt.AlignVCenter
        p.drawText(QRect(52, 0, self.name_w, h), flags, self.name)
        color.setAlpha(190)
        p.setPen(color)
        p.drawText(QRect(52 + self.name_w + 20, 0, self.PATH_W, h), flags, self.path)


class SettingsDialog(FitDialog):
    def __init__(self, main):
        super().__init__(main)
        self.main = main
        self.store = main.store
        self.setWindowTitle("Settings")
        self.setMinimumWidth(600)

        path_edit = QLineEdit(str(self.store.path))
        path_edit.setReadOnly(True)

        b_reveal = QPushButton("Show in folder")
        b_reveal.clicked.connect(lambda: reveal_file(self.store.path))
        b_open = QPushButton("Open JSON file")
        b_open.clicked.connect(lambda: open_path(str(self.store.path)))
        b_copy = QPushButton("Copy path")
        b_copy.clicked.connect(lambda: QGuiApplication.clipboard().setText(str(self.store.path)))
        b_reload = QPushButton("Reload from file")
        b_reload.clicked.connect(self.reload)
        brow = QHBoxLayout()
        for b in (b_reveal, b_open, b_copy, b_reload):
            brow.addWidget(b)

        self.spin = QSpinBox()
        self.spin.setRange(99, 300)  # the lowest value stands for "Auto"
        self.spin.setSpecialValueText("Auto")
        self.spin.setSingleStep(10)
        self.spin.setSuffix(" px")
        self.spin.setValue(int(self.store.settings.get("tile_size", 0)) or 99)

        self.spins = {}
        sizes = QGridLayout()
        sizes.setSpacing(6)
        rows = [("tile_size", "Medium", 100, 300)] + [(k, *v) for k, v in CUSTOM_SIZES.items()]
        rows.insert(0, rows.pop(1))  # Small, Medium, Wide, Large
        for row, (key, label, lo, hi) in enumerate(rows):
            spin = self.spin if key == "tile_size" else QSpinBox()
            if key != "tile_size":
                spin.setRange(lo - 1, hi)  # the lowest value stands for "Auto"
                spin.setSpecialValueText("Auto")
                spin.setSingleStep(10)
                spin.setSuffix(" px")
                spin.setValue(custom_size(self.store.settings, key) or lo - 1)
            b = QPushButton("Auto")
            default = spin.minimum()
            b.clicked.connect(lambda _=False, s=spin, v=default: s.setValue(v))
            sizes.addWidget(QLabel(label), row, 0)
            sizes.addWidget(spin, row, 1)
            sizes.addWidget(b, row, 2)
            self.spins[key] = spin
        sizes.setColumnStretch(1, 1)

        b_export = QPushButton("Export all settings…")
        b_export.setToolTip("Saves tiles, settings and icons to a folder you choose")
        b_export.clicked.connect(self.export_settings)
        b_import = QPushButton("Import all settings…")
        b_import.setToolTip("Replaces tiles, settings and icons with those from a chosen folder")
        b_import.clicked.connect(self.import_settings)
        xrow = QHBoxLayout()
        xrow.addWidget(b_export)
        xrow.addWidget(b_import)
        xrow.addStretch()

        note = QLabel("After editing the JSON by hand click “Reload from file”. "
                      "Note: changes in the app overwrite the file.")
        note.setWordWrap(True)
        note.setStyleSheet("color: #8a8a8a;")

        bb = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        bb.button(QDialogButtonBox.Ok).setText("Save")
        bb.button(QDialogButtonBox.Cancel).setText("Cancel")
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)

        lay = QVBoxLayout(self)
        lay.setSpacing(10)
        lay.addWidget(QLabel("Data file (JSON)"))
        lay.addWidget(path_edit)
        lay.addLayout(brow)
        lay.addWidget(note)
        lay.addSpacing(8)
        lay.addWidget(QLabel("Backup / transfer to another computer"))
        lay.addLayout(xrow)
        lay.addSpacing(8)
        lay.addWidget(QLabel("Tile sizes (Auto = derived from Medium; Medium Auto = 160 px)"))
        lay.addLayout(sizes)
        lay.addStretch()
        lay.addWidget(bb)

    def sync_spins(self):
        for key, spin in self.spins.items():  # otherwise Save would bring the old sizes back
            if key == "tile_size":
                spin.setValue(int(self.store.settings.get(key, 0)) or spin.minimum())
            else:
                spin.setValue(custom_size(self.store.settings, key) or spin.minimum())

    def spin_values(self) -> dict:
        return {key: 0 if spin.value() == spin.minimum() else spin.value()
                for key, spin in self.spins.items()}

    def reload(self):
        if self.main.reload_from_disk():
            self.sync_spins()
            QMessageBox.information(self, "Settings", "Data loaded from the JSON file.")

    def export_settings(self):
        d = QFileDialog.getExistingDirectory(self, "Export settings – choose a destination folder")
        if not d:
            return
        dest = Path(d)
        if (dest / BUNDLE_JSON).exists() and QMessageBox.question(
                self, "Export", f"{BUNDLE_JSON} already exists in this folder.\nOverwrite it?") != QMessageBox.Yes:
            return
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            stats = export_bundle(self.store, dest, self.spin_values())
        except Exception as e:  # noqa
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, "Export", f"Export failed:\n{e}")
            return
        QApplication.restoreOverrideCursor()
        msg = f"Exported {stats['tiles']} tile(s) and {stats['icons']} icon(s) to:\n{dest}"
        if stats["missing"]:
            msg += f"\n\n{stats['missing']} icon file(s) were not found and were skipped."
        QMessageBox.information(self, "Export", msg)

    def import_settings(self):
        d = QFileDialog.getExistingDirectory(self, "Import settings – choose the exported folder")
        if not d:
            return
        src = Path(d)
        if find_bundle(src) is None:
            QMessageBox.warning(self, "Import", f"No {BUNDLE_JSON} found in this folder.")
            return
        if QMessageBox.question(
                self, "Import",
                "This replaces ALL current tiles and settings with the ones from:\n"
                f"{src}\n\nThe current data file is saved as tiles.before_import.json. Continue?"
        ) != QMessageBox.Yes:
            return
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            stats = import_bundle(self.store, src)
        except Exception as e:  # noqa
            QApplication.restoreOverrideCursor()
            QMessageBox.critical(self, "Import", f"Import failed (nothing was changed):\n{e}")
            return
        QApplication.restoreOverrideCursor()
        self.main.refresh()
        self.sync_spins()
        QMessageBox.information(self, "Import",
                                f"Imported {stats['tiles']} tile(s) and {stats['icons']} icon(s).")

    def accept(self):
        self.store.settings.update(self.spin_values())
        self.main.commit()
        super().accept()


# --------------------------------------------------------------------------- #
#  Okno główne
# --------------------------------------------------------------------------- #

RAIL_BG = "#0a0b0f"      # darker than the panel, so inactive tabs recede
RAIL_LINE = "#2c303c"
PANEL_BG = "#13141a"     # the window / panel color (Window role of the palette)


def rail_font(base: QFont, style=None) -> QFont:
    st = style or {}
    f = QFont(base)
    if st.get("name_font"):
        f.setFamilies([st["name_font"]])  # setFamily() loses to the style sheet's family list
    f.setPointSizeF(st.get("name_size") or 8)
    return f


RAIL_CELL_W = 78


def rail_cell_height(text, style=None, base_font=None) -> int:
    st = style or {}
    isz = st.get("icon_size") or 28
    if not st.get("show_name", True):
        return isz + 22
    fm = QFontMetrics(rail_font(base_font or QApplication.font(), st))
    return 9 + isz + 3 + len(wrap_text(text, fm, RAIL_CELL_W - 16)) * fm.lineSpacing() + 10


def wrap_text(text: str, fm: QFontMetrics, width: int) -> list:
    """Wraps at spaces; a word wider than the line is broken into pieces. Never shortens the text."""
    lines, cur = [], ""
    for word in (text or "").split():
        while fm.horizontalAdvance(word) > width:
            if cur:
                lines.append(cur)
                cur = ""
            k = len(word)
            while k > 1 and fm.horizontalAdvance(word[:k]) > width:
                k -= 1
            lines.append(word[:k])
            word = word[k:]
        if not word:
            continue
        trial = f"{cur} {word}" if cur else word
        if fm.horizontalAdvance(trial) <= width:
            cur = trial
        else:
            lines.append(cur)
            cur = word
    if cur:
        lines.append(cur)
    return lines or [""]


def rail_cell(p, r, text, kind, selected, hover, draw_icon, style=None):
    """One cell of the left rail: icon on top, a small caption below.
    kind "tab": the active one has the panel color and opens into the panel, inactive ones are darker."""
    p.setRenderHint(QPainter.Antialiasing)
    p.setRenderHint(QPainter.SmoothPixmapTransform)
    p.setRenderHint(QPainter.TextAntialiasing)
    cell = QRectF(r)
    if kind == "tab" and selected:
        k, l, t, b = 14, cell.left() + 4, cell.top() + 2, cell.bottom() - 2
        right = cell.right() + 1  # also covers the separator line of the rail
        path = QPainterPath()
        path.moveTo(right, t)
        path.lineTo(l + k, t)
        path.quadTo(l, t, l, t + k)
        path.lineTo(l, b - k)
        path.quadTo(l, b, l + k, b)
        path.lineTo(right, b)
        p.fillPath(path, QColor(PANEL_BG))
        p.setPen(QPen(QColor(RAIL_LINE), 1))
        p.setBrush(Qt.NoBrush)
        p.drawPath(path)  # open path: no border on the side that joins the panel
    elif kind == "tab":
        p.setPen(QPen(QColor("#1c1f29"), 1))
        p.setBrush(QColor("#171a24" if hover else "#0e0f14"))
        p.drawRoundedRect(cell.adjusted(4.5, 2.5, -8.5, -2.5), 12, 12)
    elif hover:
        p.setPen(Qt.NoPen)
        p.setBrush(QColor("#232736"))
        p.drawRoundedRect(cell.adjusted(5, 2, -5, -2), 12, 12)
    st = style or {}
    isz = st.get("icon_size") or 28
    show = bool(st.get("show_name", True))
    cx = r.center().x() - (2 if kind == "tab" else 0)
    f = rail_font(p.font(), st)
    fm = QFontMetrics(f)
    width = r.width() - 16
    box_x = cx - width // 2
    ix = {"l": box_x + 2, "r": box_x + width - isz - 2}.get(st.get("icon_align", "c"), cx - isz // 2)
    iy = r.top() + 9 if show else r.top() + (r.height() - isz) // 2
    draw_icon(p, QRect(ix, iy, isz, isz))
    if not show:
        return
    p.setFont(f)
    custom = QColor(st["name_color"]) if st.get("name_color") else None
    if custom:
        if not (selected or hover):
            custom.setAlpha(205)
        p.setPen(custom)
    else:
        p.setPen(QColor("#ffffff" if selected else ("#e4e7f2" if hover else "#8f96ab")))
    ax = {"l": Qt.AlignLeft, "r": Qt.AlignRight}.get(st.get("name_align", "c"), Qt.AlignHCenter)
    for i, line in enumerate(wrap_text(text, fm, width)):
        p.drawText(QRect(box_x, iy + isz + 3 + i * fm.lineSpacing(), width, fm.lineSpacing()),
                   ax | Qt.AlignVCenter, line)


class RailDelegate(QStyledItemDelegate):
    CELL = QSize(78, 76)

    def sizeHint(self, option, index):
        style = index.data(Qt.UserRole + 1) or {}
        return QSize(self.CELL.width(), rail_cell_height(index.data(Qt.DisplayRole), style, option.font))

    def paint(self, p, option, index):
        icon = index.data(Qt.DecorationRole)
        p.save()
        rail_cell(p, option.rect, index.data(Qt.DisplayRole), "tab",
                  bool(option.state & QStyle.State_Selected), bool(option.state & QStyle.State_MouseOver),
                  lambda q, rect: icon.paint(q, rect, Qt.AlignCenter, QIcon.Normal) if isinstance(icon, QIcon) else None,
                  index.data(Qt.UserRole + 1) or {})
        p.restore()


class RailButton(QAbstractButton):
    """The "New tab" button at the bottom of the rail."""

    def __init__(self, text, tip):
        super().__init__()
        self.setText(text)
        self.setToolTip(tip)
        self.setFixedSize(68, 70)
        self.setAttribute(Qt.WA_Hover)

    def paintEvent(self, _):
        p = QPainter(self)
        hover = self.underMouse()

        def draw(q, rect):
            q.setPen(QPen(QColor("#e4e7f2" if hover else "#aeb4c6"), 1.8, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin))
            c = QPointF(rect.center()) + QPointF(0.5, 0.5)
            q.drawLine(c + QPointF(-9, 0), c + QPointF(9, 0))
            q.drawLine(c + QPointF(0, -9), c + QPointF(0, 9))
        rail_cell(p, self.rect(), self.text(), "button", False, hover, draw)


class RailPanel(QWidget):
    """Full-height strip on the left edge; its right edge is a thin line the active tab opens across."""

    def paintEvent(self, _):
        p = QPainter(self)
        p.fillRect(self.rect(), QColor(RAIL_BG))
        p.fillRect(QRect(self.width() - 1, 0, 1, self.height()), QColor(RAIL_LINE))


class MainWindow(QMainWindow):
    def __init__(self, store: Store):
        super().__init__()
        self.store = store
        self.setWindowTitle("Shortcut Panel")
        w, h = store.settings.get("window", [980, 680])
        self.resize(int(w), int(h))

        central = QWidget()
        self.setCentralWidget(central)
        root = QHBoxLayout(central)
        root.setContentsMargins(0, 0, 0, 0)
        root.setSpacing(0)
        root.addWidget(self.build_sidebar())
        content = QWidget()
        root.addWidget(content, 1)
        v = QVBoxLayout(content)
        v.setContentsMargins(0, 0, 0, 0)
        v.setSpacing(0)

        title = QLabel("Shortcut Panel")
        title.setStyleSheet("font-size: 24pt; font-weight: 600; color: #f4f5fa;")
        gear = QPushButton("⚙")
        gear.setToolTip("Settings")
        gear.setFixedSize(42, 38)
        gear.setCursor(Qt.PointingHandCursor)
        gear.setStyleSheet("QPushButton { font-size: 16pt; border: none; background: transparent; padding: 0; }"
                           "QPushButton:hover { background: #3e3e42; }")
        gear.clicked.connect(self.open_settings)
        head = QHBoxLayout()
        head.setContentsMargins(28, 16, 16, 6)
        self.search = QLineEdit()
        self.search.setPlaceholderText("Search shortcuts…  (Ctrl+F)")
        self.search.setClearButtonEnabled(True)
        self.search.setFixedWidth(340)
        self.search.setMinimumHeight(34)
        self.search.textChanged.connect(self.on_search)
        self.search.returnPressed.connect(self.open_current_result)
        self.search.installEventFilter(self)
        QShortcut(QKeySequence("Ctrl+F"), self, activated=self.focus_search)

        head.addWidget(title)
        head.addStretch()
        head.addWidget(self.search)
        head.addSpacing(8)
        self.sort_btn = QPushButton()
        self.sort_btn.setProperty("dropdown", True)
        self.sort_btn.setMinimumHeight(34)
        sm = QMenu(self.sort_btn)
        group = QActionGroup(self)
        for key, label in SORT_MODES:
            a = sm.addAction(label)
            a.setCheckable(True)
            a.setChecked(key == store.settings.get("sort", "custom"))
            a.setData(key)
            group.addAction(a)
            a.triggered.connect(lambda _=False, k=key: self.set_sort(k))
        self.sort_btn.setMenu(sm)
        head.addWidget(self.sort_btn)
        head.addSpacing(8)
        head.addWidget(gear)
        v.addLayout(head)

        self.grid = TileGrid()
        self.grid.tileClicked.connect(self.on_tile_clicked)
        self.grid.tileMenu.connect(self.show_tile_menu)
        self.grid.tileDropped.connect(self.on_tile_drop)
        self.grid.tileReordered.connect(self.reorder_tile)
        self.setAcceptDrops(True)
        self.grid.addClicked.connect(self.add_tile)

        self.results = QListWidget()
        self.results.setIconSize(QSize(28, 28))
        self.results.setFocusPolicy(Qt.NoFocus)
        self.results.itemClicked.connect(self.open_result)
        self.results.setStyleSheet("QListWidget::item { padding: 9px 8px; }")
        self.no_results = QLabel("No matching shortcuts")
        self.no_results.setAlignment(Qt.AlignCenter)
        self.no_results.setStyleSheet("color: #8a8a8a; padding: 24px;")
        rpage = QWidget()
        rl = QVBoxLayout(rpage)
        rl.setContentsMargins(28, 8, 28, 8)
        rl.addWidget(self.results, 1)
        rl.addWidget(self.no_results)
        self._result_items = []

        self.stack = QStackedWidget()
        self.stack.addWidget(self.grid)
        self.stack.addWidget(rpage)
        v.addWidget(self.stack, 1)

        hint = QLabel("Click a tile to open   ·   Right-click: edit   ·   Ctrl+F: search   ·   Drop files or shortcuts on a tile")
        hint.setStyleSheet("color: #6f6f6f; padding: 6px 28px 10px 28px;")
        v.addWidget(hint)

        self.refresh()
        self.search.setFocus()
        if store.backup:
            QTimer.singleShot(200, lambda: QMessageBox.warning(
                self, "Shortcut Panel",
                f"The JSON file was corrupted – an empty configuration was created.\n"
                f"Backup of the old file:\n{store.backup}"))

    # --- zakładki (pasek po lewej)
    def build_sidebar(self):
        side = RailPanel()
        side.setFixedWidth(84)
        b_add = RailButton("New tab", "Add a new tab")
        b_add.clicked.connect(self.add_tab)

        self.tab_list = QListWidget()
        self.tab_list.setObjectName("tabs")
        self.tab_list.setItemDelegate(RailDelegate(self.tab_list))
        self.tab_list.setIconSize(QSize(28, 28))
        self.tab_list.setSpacing(1)
        self.tab_list.setFocusPolicy(Qt.NoFocus)
        self.tab_list.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        self.tab_list.setVerticalScrollBarPolicy(Qt.ScrollBarAlwaysOff)  # the wheel still scrolls
        self.tab_list.setVerticalScrollMode(QAbstractItemView.ScrollPerPixel)
        self.tab_list.setContextMenuPolicy(Qt.CustomContextMenu)
        self.tab_list.setStyleSheet("#tabs { background: transparent; border: none; padding: 0; }")
        self.tab_list.currentItemChanged.connect(self.on_tab_changed)
        self.tab_list.customContextMenuRequested.connect(self.show_tab_menu)

        lay = QVBoxLayout(side)
        lay.setContentsMargins(6, 12, 0, 10)  # no margin on the right: the active tab touches the panel
        lay.setSpacing(6)
        lay.addWidget(self.tab_list, 1)
        lay.addWidget(b_add, 0, Qt.AlignHCenter)
        return side

    def cur_tab(self) -> str:
        tid = self.store.settings.get("tab")
        if self.store.tab(tid) is None:
            tid = self.store.tabs[0]["id"]
            self.store.settings["tab"] = tid
        return tid

    def refresh_tabs(self):
        cur = self.cur_tab()
        self.tab_list.blockSignals(True)
        self.tab_list.clear()
        for t in self.store.tabs:
            pm = tab_icon(t).pixmap(QSize(64, 64))
            ic = QIcon()
            ic.addPixmap(pm, QIcon.Normal)
            ic.addPixmap(pm, QIcon.Selected)  # otherwise Qt blends the icon with the highlight color
            li = QListWidgetItem(ic, t["name"])
            li.setData(Qt.UserRole, t["id"])
            li.setData(Qt.UserRole + 1, dict(t))  # style fields for the delegate
            li.setToolTip(t["name"])
            self.tab_list.addItem(li)
            if t["id"] == cur:
                self.tab_list.setCurrentItem(li)
        self.tab_list.blockSignals(False)

    def on_tab_changed(self, cur, _prev):
        if cur is None:
            return
        self.search.clear()  # otherwise the search results would hide the tiles
        self.store.settings["tab"] = cur.data(Qt.UserRole)
        self.refresh(rebuild_tabs=False)

    def add_tab(self):
        dlg = TabDialog(make_tab(), self, new=True)
        if dlg.exec() == QDialog.Accepted:
            tab = dlg.result_tab()
            self.store.tabs.append(tab)
            self.store.settings["tab"] = tab["id"]
            self.commit()

    def edit_tab(self, tid):
        i = next((k for k, t in enumerate(self.store.tabs) if t["id"] == tid), -1)
        if i < 0:
            return
        dlg = TabDialog(self.store.tabs[i], self)
        if dlg.exec() == QDialog.Accepted:
            self.store.tabs[i] = dlg.result_tab()
            self.commit()

    def move_tab(self, tid, d):
        tabs = self.store.tabs
        i = next((k for k, t in enumerate(tabs) if t["id"] == tid), -1)
        j = i + d
        if i >= 0 and 0 <= j < len(tabs):
            tabs[i], tabs[j] = tabs[j], tabs[i]
            self.commit()

    def delete_tab(self, tid):
        tab = self.store.tab(tid)
        if tab is None or len(self.store.tabs) < 2:
            return
        n = sum(1 for t in self.store.tiles if t.get("tab") == tid)
        text = f"Delete tab “{tab['name']}”" + (f" together with its {n} tile(s)?" if n else "?")
        if QMessageBox.question(self, "Delete tab", text) != QMessageBox.Yes:
            return
        self.store.data["tiles"] = [t for t in self.store.tiles if t.get("tab") != tid]
        self.store.tabs.remove(tab)
        self.commit()

    def show_tab_menu(self, pos):
        li = self.tab_list.itemAt(pos)
        m = QMenu(self)
        if li is not None:
            tid = li.data(Qt.UserRole)
            row = self.tab_list.row(li)
            m.addAction("Edit tab…", lambda: self.edit_tab(tid))
            up = m.addAction("Move up", lambda: self.move_tab(tid, -1))
            down = m.addAction("Move down", lambda: self.move_tab(tid, 1))
            up.setEnabled(row > 0)
            down.setEnabled(row < self.tab_list.count() - 1)
            m.addSeparator()
            m.addAction("Delete tab", lambda: self.delete_tab(tid)).setEnabled(self.tab_list.count() > 1)
            m.addSeparator()
        m.addAction("New tab…", self.add_tab)
        m.exec(self.tab_list.viewport().mapToGlobal(pos))

    # --- dane
    def refresh(self, rebuild_tabs=True):
        if rebuild_tabs:
            self.refresh_tabs()
        mode = self.store.settings.get("sort", "custom")
        if mode not in dict(SORT_MODES):
            mode = "custom"
        cur = self.cur_tab()
        tiles = [t for t in self.store.tiles if t.get("tab") == cur]
        if mode != "custom":
            tiles = sorted(tiles, key=SORT_KEYS[mode], reverse=mode == "za")
        self.sort_btn.setText(f"Sort: {dict(SORT_MODES)[mode].split(' (')[0]}")
        for a in self.sort_btn.menu().actions():  # after an import the mode may have changed
            a.setChecked(a.data() == mode)
        self.grid.draggable = mode == "custom"
        self.grid.set_tiles(tiles, self.store.settings)
        if self.search.text().strip():
            self.on_search()

    def set_sort(self, mode):
        self.store.settings["sort"] = mode
        self.commit()

    def reorder_tile(self, src, dst):
        i, j = self.store.index(src), self.store.index(dst) if dst else len(self.store.tiles) - 1
        if i >= 0 and j >= 0 and i != j:
            self.store.tiles.insert(j, self.store.tiles.pop(i))
            QTimer.singleShot(0, self.commit)

    def commit(self):
        self.store.save()
        self.refresh()

    def reload_from_disk(self) -> bool:
        try:
            self.store.load()
        except Exception as e:  # noqa
            QMessageBox.critical(self, "Shortcut Panel", f"Could not load the JSON file:\n{e}")
            return False
        self.refresh()
        return True

    # --- przeciąganie plików
    def on_tile_drop(self, tid, paths):
        tile = self.store.tile(tid)
        if not tile:
            return
        if tile["mode"] == "single" and tile["items"]:
            if QMessageBox.question(
                    self, "Shortcut Panel",
                    "This tile is in single mode and already has a shortcut.\n"
                    "Switch it to list mode and add the dropped shortcuts?") != QMessageBox.Yes:
                return
            tile["mode"] = "list"
        QApplication.setOverrideCursor(Qt.WaitCursor)
        try:
            items, skipped = items_from_paths([Path(p) for p in paths])
        finally:
            QApplication.restoreOverrideCursor()
        tile["items"].extend(items)
        self.commit()
        if skipped:
            QMessageBox.information(self, "Shortcut Panel", f"Skipped {skipped} unreadable shortcuts.")

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls() or e.mimeData().hasFormat(TILE_MIME):
            e.acceptProposedAction()

    def dropEvent(self, e):
        # upuszczenie na puste miejsce: każdy plik / skrót tworzy nowy kafelek
        if e.mimeData().hasFormat(TILE_MIME):
            self.reorder_tile(bytes(e.mimeData().data(TILE_MIME)).decode(), "")
            return
        paths = [Path(u.toLocalFile()) for u in e.mimeData().urls() if u.isLocalFile()]
        if not paths:
            return
        items, skipped = items_from_paths(paths)
        for it in items:
            t = make_tile(it["name"], tab=self.cur_tab())
            t["items"] = [it]
            self.store.tiles.append(t)
        self.commit()
        if skipped:
            QMessageBox.information(self, "Shortcut Panel", f"Skipped {skipped} unreadable shortcuts.")

    # --- wyszukiwanie
    def focus_search(self):
        self.search.setFocus()
        self.search.selectAll()

    def on_search(self, _=None):
        q = self.search.text().strip().lower()
        if not q:
            self.stack.setCurrentIndex(0)
            return
        words = q.split()
        self.results.clear()
        self._result_items = []
        for t in self.store.tiles:
            for it in t["items"]:
                loc = it.get("target") or it.get("command") or it.get("origin") or ""
                hay = " ".join([it.get("name", ""), t["name"], loc,
                                it.get("origin", "")]).lower()
                if all(w in hay for w in words):
                    li = QListWidgetItem(item_icon(it), f"{it['name']}    ·    {t['name']}")
                    li.setToolTip(loc)
                    self.results.addItem(li)
                    self._result_items.append(it)
        self.no_results.setVisible(self.results.count() == 0)
        if self.results.count():
            self.results.setCurrentRow(0)
        self.stack.setCurrentIndex(1)

    def open_result(self, li):
        row = self.results.row(li)
        if 0 <= row < len(self._result_items):
            self.run_item(self._result_items[row])
            self.search.clear()

    def open_current_result(self):
        row = self.results.currentRow()
        if self.stack.currentIndex() == 1 and row >= 0:
            self.open_result(self.results.item(row))

    def eventFilter(self, obj, ev):
        if obj is self.search and ev.type() == QEvent.KeyPress:
            k = ev.key()
            if k in (Qt.Key_Down, Qt.Key_Up) and self.stack.currentIndex() == 1:
                n = self.results.count()
                if n:
                    row = self.results.currentRow() + (1 if k == Qt.Key_Down else -1)
                    self.results.setCurrentRow(max(0, min(n - 1, row)))
                return True
            if k == Qt.Key_Escape and self.search.text():
                self.search.clear()
                return True
        return super().eventFilter(obj, ev)

    # --- akcje
    def run_item(self, item):
        err = launch_item(item)
        if err:
            QMessageBox.warning(self, "Shortcut Panel", err)

    def on_tile_clicked(self, tid, widget):
        tile = self.store.tile(tid)
        if not tile:
            return
        items = tile["items"]
        if not items:
            self.edit_tile(tid)
            return
        if tile["mode"] == "single":
            self.run_item(items[0])
            return
        menu = self.build_list_menu(tile, widget.width())
        menu.exec(widget.mapToGlobal(QPoint(0, widget.height())))

    def build_list_menu(self, tile, min_width=0):
        """Menu z listą skrótów kafelka (kolory paska i tła z ustawień kafelka)."""
        menu = QMenu(self)
        bar = QColor(tile.get("list_color") or tile["color"])
        bg = QColor(tile["list_bg"]) if tile.get("list_bg") else None
        css = "QMenu { icon-size: 28px; "
        if bg:
            css += f"background: {bg.name()}; "
        css += "} "
        txt = QColor(tile["list_text"]) if tile.get("list_text") else None
        item_color = txt or (text_color_for(bg) if bg else None)
        if item_color:
            css += f"QMenu::item {{ color: {item_color.name()}; }} "
        hover_fg = QColor(tile["list_hover_text"]) if tile.get("list_hover_text") else text_color_for(bar)
        css += (f"QMenu::item:selected {{ background: {bar.name()}; "
                f"color: {hover_fg.name()}; }}")
        font = ""
        if tile.get("list_font"):
            family = tile["list_font"].replace('"', "")
            font += f'font-family: "{family}"; '
        if tile.get("list_size"):
            font += f"font-size: {tile['list_size']}pt; "
        if font:  # also for the wrapped-path rows, which are child widgets of the menu
            css += f" QMenu, QMenu QWidget {{ {font}}}"
        menu.setStyleSheet(css)
        menu.ensurePolished()  # so that text widths below use the chosen font
        menu.setMinimumWidth(min_width)
        if tile.get("show_path") and tile.get("full_path"):
            menu.setStyleSheet(css + " QMenu { menu-scrollable: 1; }")
            fm = menu.fontMetrics()
            name_w = min(460, max(fm.horizontalAdvance(i["name"] or "(unnamed)") for i in tile["items"]) + 4)
            fg = item_color or QColor("#eceef4")
            for it in tile["items"]:
                act = QWidgetAction(menu)
                act.setDefaultWidget(PathMenuRow(menu, act, it, name_w, bar, fg, hover_fg))
                act.triggered.connect(lambda _=False, it=it: self.run_item(it))
                menu.addAction(act)
            return menu
        for it in tile["items"]:
            text = (it["name"] or "(unnamed)").replace("&", "&&")
            loc = it.get("target") or it.get("command") or it.get("origin") or ""
            if tile.get("show_path") and loc:  # second column, shortened in the middle
                short = menu.fontMetrics().elidedText(loc, Qt.ElideMiddle, 460)
                text += "\t" + short.replace("&", "&&")
            act = menu.addAction(item_icon(it), text)
            act.triggered.connect(lambda _=False, it=it: self.run_item(it))
        return menu

    def add_tile(self):
        dlg = TileDialog(make_tile(tab=self.cur_tab()), self, new=True)
        if dlg.exec() == QDialog.Accepted:
            self.store.tiles.append(dlg.result_tile())
            self.commit()

    def edit_tile(self, tid):
        i = self.store.index(tid)
        if i < 0:
            return
        dlg = TileDialog(self.store.tiles[i], self)
        if dlg.exec() == QDialog.Accepted:
            self.store.tiles[i] = dlg.result_tile()
            self.commit()

    def rename_tile(self, tid):
        t = self.store.tile(tid)
        text, ok = ask_text(self, "Rename", "Tile name:", text=t["name"])
        if ok and text.strip():
            t["name"] = text.strip()
            self.commit()

    def set_tile_color(self, tid, hx):
        self.store.tile(tid)["color"] = QColor(hx).name()
        self.commit()

    def custom_tile_color(self, tid):
        t = self.store.tile(tid)
        c = QColorDialog.getColor(QColor(t["color"]), self, "Custom tile color")
        if c.isValid():
            self.set_tile_color(tid, c.name())

    def set_tile_icon(self, tid):
        t = self.store.tile(tid)
        v = choose_tile_icon(self, t)
        if v is None:
            return
        if v["image"] and v["image"] != t.get("icon"):
            t["icon"] = import_icon(v["image"], t["id"], t.get("icon", ""))
        elif not v["image"]:
            t["icon"] = ""
        t["icon_builtin"], t["icon_tint"] = v["builtin"], v["tint"]
        self.commit()

    def clear_tile_icon(self, tid):
        self.store.tile(tid).update(icon="", icon_builtin="", icon_tint="")
        self.commit()

    def set_tile_size(self, tid, key):
        self.store.tile(tid)["size"] = key
        self.commit()

    def tab_neighbour(self, tid, d):
        """Index (in the whole list) of the previous / next tile of the same tab, or -1."""
        tiles = self.store.tiles
        t = self.store.tile(tid)
        same = [k for k, x in enumerate(tiles) if x.get("tab") == t.get("tab")]
        pos = same.index(tiles.index(t)) + d
        return same[pos] if 0 <= pos < len(same) else -1

    def move_tile(self, tid, d):
        j = self.tab_neighbour(tid, d)
        i = self.store.index(tid)
        if i >= 0 and j >= 0:
            tiles = self.store.tiles
            tiles[i], tiles[j] = tiles[j], tiles[i]
            self.commit()

    def move_tile_to_tab(self, tid, tab_id):
        self.store.tile(tid)["tab"] = tab_id
        self.commit()

    def delete_tile(self, tid):
        t = self.store.tile(tid)
        if QMessageBox.question(self, "Delete tile",
                                f"Delete tile “{t['name']}”?") == QMessageBox.Yes:
            self.store.tiles.remove(t)
            self.commit()

    def show_tile_menu(self, tid, pos):
        i = self.store.index(tid)
        if i < 0:
            return
        m = QMenu(self)
        m.addAction("Edit tile…", lambda: self.edit_tile(tid))
        m.addAction("Rename…", lambda: self.rename_tile(tid))
        cm = m.addMenu("Change color")
        for nm, hx in PALETTE:
            a = cm.addAction(color_icon(hx), nm)
            a.triggered.connect(lambda _=False, hx=hx: self.set_tile_color(tid, hx))
        cm.addSeparator()
        cm.addAction("Custom color…", lambda: self.custom_tile_color(tid))
        sm = m.addMenu("Size")
        cur = self.store.tiles[i].get("size", "medium")
        for key, label in SIZE_LABELS:
            a = sm.addAction(label)
            a.setCheckable(True)
            a.setChecked(key == cur)
            a.triggered.connect(lambda _=False, k=key: self.set_tile_size(tid, k))
        m.addAction("Change icon…", lambda: self.set_tile_icon(tid))
        if self.store.tiles[i].get("icon") or self.store.tiles[i].get("icon_builtin"):
            m.addAction("Remove custom icon", lambda: self.clear_tile_icon(tid))
        m.addSeparator()
        left = m.addAction("Move earlier", lambda: self.move_tile(tid, -1))
        right = m.addAction("Move later", lambda: self.move_tile(tid, 1))
        custom = self.store.settings.get("sort", "custom") == "custom"
        left.setEnabled(custom and self.tab_neighbour(tid, -1) >= 0)
        right.setEnabled(custom and self.tab_neighbour(tid, 1) >= 0)
        others = [t for t in self.store.tabs if t["id"] != self.store.tiles[i].get("tab")]
        if others:
            tm = m.addMenu("Move to tab")
            for t in others:
                tm.addAction(tab_icon(t), t["name"].replace("&", "&&"),
                             lambda tab_id=t["id"]: self.move_tile_to_tab(tid, tab_id))
        m.addSeparator()
        m.addAction("Delete tile", lambda: self.delete_tile(tid))
        m.exec(pos)

    def open_settings(self):
        SettingsDialog(self).exec()

    def closeEvent(self, e):
        self.store.settings["window"] = [self.normalGeometry().width(), self.normalGeometry().height()]
        try:
            self.store.save()
        except Exception:
            pass
        super().closeEvent(e)


APP_ID = "shortcut_panel"  # taskbar identity (Windows) / .desktop file name (Linux)


def program_dir() -> Path:
    """Folder of the script, or of the executable when frozen (PyInstaller)."""
    return Path(sys.executable if getattr(sys, "frozen", False) else __file__).resolve().parent


def set_windows_app_id():
    """Without an own ID the taskbar groups the window under Python and shows its icon."""
    if sys.platform == "win32":
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(APP_ID)
        except Exception:
            pass


def install_desktop_entry(icon: Path):
    """Linux: Wayland takes the taskbar icon from a .desktop file, not from the window."""
    if not sys.platform.startswith("linux"):
        return

    def quote(arg):
        for ch in ("\\", '"', "`", "$"):
            arg = arg.replace(ch, "\\" + ch)
        arg = arg.replace("\\", "\\\\").replace("%", "%%")
        return f'"{arg}"'

    cmd = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, str(Path(__file__).resolve())]
    marker = "X-ShortcutPanel-Generated=true"
    text = ("[Desktop Entry]\nType=Application\nName=Shortcut Panel\n"
            f"Exec={' '.join(map(quote, cmd))}\nIcon={icon}\n"
            f"StartupWMClass={APP_ID}\nTerminal=false\nCategories=Utility;\n{marker}\n")
    try:
        base = Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local" / "share")
        entry = base / "applications" / f"{APP_ID}.desktop"
        if entry.exists():
            old = entry.read_text(encoding="utf-8")
            if old == text or marker not in old:  # up to date, or made by the user
                return
        entry.parent.mkdir(parents=True, exist_ok=True)
        entry.write_text(text, encoding="utf-8")
    except (OSError, UnicodeError):
        pass


def apply_app_icon(app: QApplication):
    """icons/shortcut_panel.ico next to the program -> every window, dialog and the taskbar."""
    path = program_dir() / "icons" / "shortcut_panel.ico"
    icon = QIcon(str(path))
    if not path.is_file() or icon.isNull():
        return
    app.setWindowIcon(icon)
    install_desktop_entry(path)


def main():
    QCoreApplication.setApplicationName(APP_NAME)
    set_windows_app_id()  # before the first window is created
    app = QApplication(sys.argv)
    app.setApplicationDisplayName("Shortcut Panel")
    app.setDesktopFileName(APP_ID)
    apply_app_icon(app)
    apply_dark_theme(app)
    app.installEventFilter(HandCursor(app))
    win = MainWindow(Store(data_file_path()))
    fit_to_screen(win)  # size used after un-maximizing
    win.showMaximized()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
