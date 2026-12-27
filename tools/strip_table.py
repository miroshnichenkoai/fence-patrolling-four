import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certificate import Leg, strips
from verify import Plan, load


def waits(plan: Plan, order: list[Leg], place: int) -> list[Fraction]:
    times = [leg.slope * place + leg.base for leg in order]
    return [(b - a) / plan.unit for a, b in zip(times, times[1:] + [times[0] + plan.period])]


def decimal(value: Fraction) -> str:
    return f"{float(value):.10g}"


def main(file: Path) -> None:
    plan = load(file)
    low, count = 0, 0
    print("|Strip|Legs used, in order of time|Longest wait, lower edge|Longest wait, upper edge|\n|---|---|---:|---:|")
    for high, order in strips(plan):
        edges = [waits(plan, order, place) for place in (low, high)]
        if max(map(max, edges)) > 1:
            raise ValueError(f"a wait above 1 in the strip from {low} to {high}")
        count += sum(map(len, edges))
        names = " ".join(f"{'ABCDEF'[leg.agent]}{leg.index + 1}" for leg in order)
        print(f"|{decimal(Fraction(low, plan.unit))} to {decimal(Fraction(high, plan.unit))}|{names}|{max(edges[0])}|{max(edges[1])}|")
        low = high
    print(f"\n{count} waits checked")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
