from data import STRONG, partition_plan, unrolled
from style import AGENTS, BAD, NAMES, RULE, heading, new_figure, save, set_style

PERIOD = 4.3


def main() -> None:
    set_style()
    fig = new_figure(11.6, 5.2)
    left, right = fig.subplots(1, 2, sharey=True, gridspec_kw={"left": 0.065, "right": 0.955, "top": 0.84, "bottom": 0.1, "wspace": 0.1})
    split = partition_plan(STRONG.speeds, STRONG.unit)
    for ax, plan, title, note in (
        (left, split, "Split the fence: length 43", "each agent keeps its own stretch"),
        (right, STRONG, "Our schedule: length 43.6875", "C and D run almost the whole fence, A and B guard the ends"),
    ):
        for agent in range(4):
            times, places = unrolled(plan, agent, 0, PERIOD)
            ax.plot(times, places, color=AGENTS[agent], linewidth=2.2, solid_joinstyle="round", clip_on=True)
        ax.set_xlim(0, PERIOD)
        ax.set_ylim(-0.9, 44.6)
        ax.axhline(0, color=RULE, linewidth=1, zorder=0)
        ax.axhline(43.6875, color=RULE, linewidth=1, zorder=0)
        ax.set_xticks([0, 1, 2, 3, 4])
        ax.set_yticks([0, 10, 20, 30, 40])
        ax.grid(axis="x")
        ax.set_xlabel("time")
        heading(ax, title, note)
    left.set_ylabel("position on the fence")
    left.axhspan(43, 43.6875, color=BAD, alpha=0.28, linewidth=0)
    left.text(2.0, 42.4, "never visited", ha="center", va="top", color=BAD, fontsize=10.5, fontweight="bold")
    for agent, place in enumerate((0.4, 2.6, 13.5, 34.3)):
        left.text(4.36, place, NAMES[agent], color=AGENTS[agent], fontsize=12, fontweight="bold", va="center", ha="left", clip_on=False)
    for agent, place in ((0, -0.2), (1, 40.3), (2, 2.2), (3, 43.4)):
        right.text(4.36, place, f"{NAMES[agent]}", color=AGENTS[agent], fontsize=12, fontweight="bold", va="center", ha="left", clip_on=False)
    save(fig, "figure1.png")


if __name__ == "__main__":
    main()
