from fractions import Fraction

import numpy as np
from matplotlib.colors import LinearSegmentedColormap, to_rgb
from PIL import Image

from data import STRONG, partition_plan
from style import AGENTS, BAD, INK, NAMES, SOFT, new_figure, set_style
from verify import Plan, moving_legs

FRAMES, CELLS, PERIOD = 172, 720, 4.3
LENGTH = 43.6875
SHADES = LinearSegmentedColormap.from_list("waits", ["#eef3f7", "#8fb3d9", "#1d3f66"])


def visit_table(plan: Plan, places: np.ndarray) -> list[np.ndarray]:
    legs = moving_legs(plan)
    unit, period = plan.unit, plan.period / plan.unit
    table = []
    for x in places:
        here = [float(leg.slope * Fraction(x) + leg.base / unit) % period for leg in legs if leg.low <= x * unit <= leg.high]
        table.append(np.array(sorted(here)))
    return table


def age(table: list[np.ndarray], period: float, now: float) -> np.ndarray:
    return np.array([np.min((now - visits) % period) if len(visits) else np.nan for visits in table])


def place(plan: Plan, agent: int, now: float) -> float:
    path, tick = plan.paths[agent], now * plan.unit
    start = path[0][0]
    return float(np.interp(start + (tick - start) % plan.period, [t for t, _ in path], [x for _, x in path])) / plan.unit


def gif_palette() -> Image.Image:
    waits = [SHADES(step / 95)[:3] for step in range(96)]
    inks = [to_rgb(color) for color in (*AGENTS, BAD, INK, SOFT)]
    faded = [tuple(1 - (1 - part) * step / 12 for part in ink) for ink in inks for step in range(13)]
    colors = [round(255 * part) for color in (*waits, *faded) for part in color]
    palette = Image.new("P", (1, 1))
    palette.putpalette(colors + [255] * (768 - len(colors)))
    return palette


def main() -> None:
    set_style()
    split = partition_plan(STRONG.speeds, STRONG.unit)
    places = (np.arange(CELLS) + 0.5) * LENGTH / CELLS
    rows = [("Split the fence", split, visit_table(split, places)), ("Our schedule", STRONG, visit_table(STRONG, places))]
    shades = SHADES.with_extremes(bad=BAD)
    frames = []
    for n in range(FRAMES):
        now = n * PERIOD / FRAMES
        fig = new_figure(9.2, 2.9)
        fig.set_dpi(100)
        for r, (title, plan, table) in enumerate(rows):
            ax = fig.add_axes((0.03, 0.585 - 0.43 * r, 0.94, 0.13), xlim=(0, LENGTH), ylim=(0, 1))
            ax.set_axis_off()
            ax.imshow(np.ma.masked_invalid(age(table, plan.period / plan.unit, now))[None], cmap=shades, vmin=0, vmax=1, aspect="auto",
                      extent=(0, LENGTH, 0, 1), interpolation="nearest")
            length = plan.length / plan.unit
            ax.text(0, 2.35, title, fontsize=13, fontweight="bold", va="center")
            ax.text(LENGTH, 2.35, f"length {length:g}" + (", red part never visited" if length < LENGTH else ", every point seen again within 1"), fontsize=11, va="center",
                    ha="right", color=BAD if length < LENGTH else INK)
            for agent in range(4):
                x = place(plan, agent, now)
                ax.plot(x, 1.0, marker="v", markersize=10, color=AGENTS[agent], markeredgecolor="white", clip_on=False, zorder=4)
                ax.text(x, 1.52, NAMES[agent], fontsize=9.5, fontweight="bold", color=AGENTS[agent], ha="center", va="center", clip_on=False, zorder=4)
        fig.text(0.03, 0.045, "Colour: time since the last visit, from just seen (light) to the limit (dark). Same four agents, speeds 3, 3, 35, 45.", fontsize=10, color=SOFT)
        fig.canvas.draw()
        frames.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]))
    palette = gif_palette()
    small = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    small[0].save("../../assets/patrol.gif", save_all=True, append_images=small[1:], duration=60, loop=0, optimize=True)


if __name__ == "__main__":
    main()
