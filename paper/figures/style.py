from pathlib import Path

from matplotlib import rcParams
from matplotlib.axes import Axes
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure

HERE = Path(__file__).parent
SCHEDULES = HERE.parents[1] / "schedules"
DPI = 200

INK = "#1f2d36"
SOFT = "#5b6b75"
RULE = "#c9d2d7"
GRID = "#e6eaec"
PANEL = "#f4f6f7"
WHITE = "#ffffff"
GOOD = "#0a8a1e"
BAD = "#c92f30"
AGENTS = ("#4a3aa7", "#1baf7a", "#2a78d6", "#eb6834")
NAMES = ("A", "B", "C", "D")


def set_style() -> None:
    rcParams.update({
        "font.family": ["Arial", "DejaVu Sans"], "font.size": 12, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": RULE, "axes.spines.top": False,
        "axes.spines.right": False, "axes.axisbelow": True, "grid.color": GRID, "text.parse_math": False,
    })


def new_figure(width: float, height: float) -> Figure:
    fig = Figure(figsize=(width, height), dpi=DPI, facecolor=WHITE)
    FigureCanvasAgg(fig)
    return fig


def heading(ax: Axes, title: str, note: str) -> None:
    ax.text(0, 1.105, title, transform=ax.transAxes, fontsize=13.5, fontweight="bold", va="bottom")
    ax.text(0, 1.03, note, transform=ax.transAxes, fontsize=11, color=SOFT, va="bottom")


def save(fig: Figure, name: str) -> None:
    fig.savefig(HERE / name, format="png", dpi=DPI)
