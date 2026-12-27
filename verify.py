import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from typing import NamedTuple

Point = tuple[int, int]


class Plan(NamedTuple):
    speeds: list[Fraction]
    unit: int
    period: int
    length: int
    paths: list[list[Point]]


class Leg(NamedTuple):
    low: int
    high: int
    slope: Fraction
    base: Fraction


def load(file: Path) -> Plan:
    raw = json.loads(file.read_text())
    paths = [[(int(t), int(x)) for t, x in path] for path in raw["paths"]]
    return Plan([Fraction(v) for v in raw["speeds"]], raw["unit"], raw["period"], raw["length"], paths)


def require_legal(plan: Plan) -> None:
    for number, (path, speed) in enumerate(zip(plan.paths, plan.speeds, strict=True)):
        if path[-1][0] - path[0][0] != plan.period or path[-1][1] != path[0][1]:
            raise ValueError(f"agent {number} does not return to its start after one period")
        for (t, x), (u, y) in zip(path, path[1:]):
            if u <= t or abs(y - x) > speed * (u - t):
                raise ValueError(f"agent {number} is too fast between {(t, x)} and {(u, y)}")
        if not all(0 <= x <= plan.length for _, x in path):
            raise ValueError(f"agent {number} leaves the fence")


def moving_legs(plan: Plan) -> list[Leg]:
    legs = []
    for path in plan.paths:
        for (t, x), (u, y) in zip(path, path[1:]):
            if x != y:
                slope = Fraction(u - t, y - x)
                legs.append(Leg(min(x, y), max(x, y), slope, t - slope * x))
    return legs


def strip_marks(legs: list[Leg], plan: Plan) -> list[Fraction]:
    marks = {Fraction(0), Fraction(plan.length)} | {Fraction(end) for leg in legs for end in (leg.low, leg.high)}
    for one, two in combinations(legs, 2):
        low, high = max(one.low, two.low), min(one.high, two.high)
        if low >= high or one.slope == two.slope:
            continue
        ends = sorted(((one.slope - two.slope) * x + one.base - two.base) / plan.period for x in (low, high))
        for lap in range(-(-ends[0].numerator // ends[0].denominator), ends[1].numerator // ends[1].denominator + 1):
            marks.add((two.base - one.base + lap * plan.period) / (one.slope - two.slope))
    return sorted(marks)


def strip_idle(legs: list[Leg], low: Fraction, high: Fraction, period: int) -> Fraction:
    middle = (low + high) / 2
    visits = sorted(((leg.slope * middle + leg.base) % period, leg.slope) for leg in legs if leg.low <= low and high <= leg.high)
    if not visits:
        raise ValueError(f"nobody visits the points between {low} and {high}")
    half = (high - low) / 2
    after = visits[1:] + [(visits[0][0] + period, visits[0][1])]
    return max(u - t + abs(q - p) * half for (t, p), (u, q) in zip(visits, after))


def longest_idle(plan: Plan) -> Fraction:
    require_legal(plan)
    legs = moving_legs(plan)
    marks = strip_marks(legs, plan)
    return max(strip_idle(legs, low, high, plan.period) for low, high in zip(marks, marks[1:])) / plan.unit


def report(file: Path) -> bool:
    plan = load(file)
    idle, length, partition = longest_idle(plan), Fraction(plan.length, plan.unit), sum(plan.speeds) / 2
    print(f"{file.name}: speeds {', '.join(map(str, plan.speeds))}; longest idle time {idle}; "
          f"length {length}; partition {partition}; gain {float(100 * (length / partition - 1)):.4f}%")
    return idle <= 1 and length > partition


if __name__ == "__main__":
    results = [report(Path(name)) for name in sys.argv[1:]]
    sys.exit(0 if results and all(results) else 1)
