from fractions import Fraction

from data import STRONG
from style import AGENTS, GRID, INK, PANEL, SOFT, new_figure, save, set_style

CHAIN = ((2, 2), (2, 3), (3, 3), (3, 4), (3, 5), (3, 7), (2, 7), (2, 2))
LOW, HIGH = Fraction(45, 16), Fraction(147, 8)


def crossing(agent: int, leg: int, place: Fraction) -> Fraction:
    (t, x), (u, y) = STRONG.paths[agent][leg], STRONG.paths[agent][leg + 1]
    return (t + (place * STRONG.unit - x) * Fraction(u - t, y - x)) / STRONG.unit


def main() -> None:
    set_style()
    fig = new_figure(11.6, 3.9)
    ax = fig.add_axes((0.105, 0.2, 0.875, 0.62))
    lap = Fraction(STRONG.period, STRONG.unit)
    times = [[crossing(agent, leg, place) + (lap if n == len(CHAIN) - 1 else 0) for n, (agent, leg) in enumerate(CHAIN)] for place in (LOW, HIGH)]
    ax.axhspan(0, 1, color=PANEL, linewidth=0)
    for (agent, _), low, high in zip(CHAIN, *times):
        ax.plot([low, high], [0, 1], color=AGENTS[agent], linewidth=2.6, marker="o", markersize=7, markeredgecolor="white", clip_on=False, zorder=3)
        ax.text(float(low + high) / 2 + 0.07, 0.5, "ABCD"[agent], color=AGENTS[agent], fontweight="bold", fontsize=12,
                ha="left", va="center")
    for row, level, side in ((times[0], -0.13, "top"), (times[1], 1.13, "bottom")):
        for one, two in zip(row, row[1:]):
            gap = two - one
            if gap > Fraction(1, 5):
                ax.annotate("", (float(two), level), (float(one), level), arrowprops={"arrowstyle": "<->", "color": SOFT, "linewidth": 1})
            ax.text(float(one + two) / 2, level + (-0.05 if side == "top" else 0.05), f"{float(gap):.3f}", ha="center", va=side, fontsize=11,
                    fontweight="bold" if gap == 1 else "normal", color=INK)
    print([[str(b - a) for a, b in zip(row, row[1:])] for row in times])
    ax.set_ylim(-0.42, 1.42)
    ax.set_xlim(float(min(min(t) for t in times)) - 0.08, float(max(max(t) for t in times)) + 0.08)
    ax.set_yticks([0, 1], [f"position\n{float(LOW):g}", f"position\n{float(HIGH):g}"])
    ax.tick_params(axis="y", length=0)
    ax.spines["left"].set_visible(False)
    ax.grid(axis="x", color=GRID)
    ax.set_xlabel("time")
    fig.text(0.105, 0.9, "Waits at the two edges of one strip. Each is at most 1, so every point between them is safe too.", fontsize=12.5, fontweight="bold")
    save(fig, "figure3.png")


if __name__ == "__main__":
    main()
