from fractions import Fraction

from data import STRONG, longest_wait_by_point, partition_plan
from style import BAD, GOOD, SOFT, heading, new_figure, save, set_style


def mean(places: list[Fraction], waits: list[Fraction]) -> Fraction:
    area = sum((b - a) * (p + q) / 2 for a, b, p, q in zip(places, places[1:], waits, waits[1:]))
    return area / (places[-1] - places[0])


def main() -> None:
    set_style()
    fig = new_figure(11.6, 4.0)
    axes = fig.subplots(1, 2, sharey=True, gridspec_kw={"left": 0.065, "right": 0.985, "top": 0.81, "bottom": 0.15, "wspace": 0.07})
    for ax, plan, color, title in (
        (axes[0], partition_plan(STRONG.speeds, STRONG.unit), SOFT, "Split the fence"),
        (axes[1], STRONG, GOOD, "Our schedule"),
    ):
        places, waits = longest_wait_by_point(plan)
        across, up = [float(x) for x in places], [float(w) for w in waits]
        ax.fill_between(across, up, color=color, alpha=0.16, linewidth=0)
        ax.plot(across, up, color=color, linewidth=2)
        ax.axhline(1, color=BAD, linewidth=1.4, linestyle=(0, (5, 3)))
        ax.set_xlim(0, 43.6875)
        ax.set_ylim(0, 1.08)
        ax.set_yticks([0, 0.5, 1])
        ax.set_xlabel("position on the fence")
        average = mean(places, waits)
        print(title, "average longest wait", average, round(float(average), 4), "max", max(waits))
        heading(ax, title, f"average over the fence: {float(average):.2f}")
    axes[0].set_ylabel("longest wait at this point")
    axes[1].text(21.8, 1.035, "limit", color=BAD, fontsize=10.5, ha="center")
    save(fig, "figure2.png")


if __name__ == "__main__":
    main()
