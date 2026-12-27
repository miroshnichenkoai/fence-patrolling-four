import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verify import Leg, Plan, load, moving_legs, strip_marks

from style import SCHEDULES

STRONG = load(SCHEDULES / "four-strong.json")


def partition_plan(speeds: list[Fraction], unit: int) -> Plan:
    paths, start = [], Fraction(0)
    for speed in speeds:
        low, high = start * unit, (start + speed / 2) * unit
        paths.append([(0, int(low)), (unit // 2, int(high)), (unit, int(low))])
        start += speed / 2
    return Plan(speeds, unit, unit, int(start * unit), paths)


def wait_lines(legs: list[Leg], middle: Fraction, period: int) -> list[tuple[Fraction, Fraction]]:
    visits = []
    for leg in legs:
        laps = (leg.slope * middle + leg.base) // period
        visits.append((leg.slope * middle + leg.base - laps * period, leg.slope, leg.base - laps * period))
    visits.sort()
    first = visits[0]
    after = visits[1:] + [(first[0] + period, first[1], first[2] + period)]
    return [(b[1] - a[1], b[2] - a[2]) for a, b in zip(visits, after)]


def longest_wait_by_point(plan: Plan) -> tuple[list[Fraction], list[Fraction]]:
    legs = moving_legs(plan)
    marks = strip_marks(legs, plan)
    places, waits = [], []
    for low, high in zip(marks, marks[1:]):
        here = [leg for leg in legs if leg.low <= low and high <= leg.high]
        lines = wait_lines(here, (low + high) / 2, plan.period)
        turns = {(d - b) / (a - c) for (a, b), (c, d) in combinations(lines, 2) if a != c}
        for x in sorted({low, high} | {x for x in turns if low < x < high}):
            places.append(x / plan.unit)
            waits.append(max(a * x + b for a, b in lines) / plan.unit)
    return places, waits


def unrolled(plan: Plan, agent: int, start: float, end: float) -> tuple[list[float], list[float]]:
    points = [(t + lap * plan.period, x) for lap in range(-2, 8) for t, x in plan.paths[agent][:-1]]
    return [t / plan.unit for t, _ in points], [x / plan.unit for _, x in points]
