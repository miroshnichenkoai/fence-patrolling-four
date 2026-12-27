import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Plan, load, longest_idle, moving_legs, strip_marks


class Leg(NamedTuple):
    agent: int
    index: int
    low: int
    high: int
    slope: Fraction
    base: Fraction


def full_speed_legs(plan: Plan) -> list[Leg]:
    legs = []
    for agent, (path, speed) in enumerate(zip(plan.paths, plan.speeds, strict=True)):
        for index, ((t, x), (u, y)) in enumerate(zip(path, path[1:])):
            if x != y and abs(y - x) == speed * (u - t):
                slope = Fraction(u - t, y - x)
                legs.append(Leg(agent, index, min(x, y), max(x, y), slope, t - slope * x))
    return legs


def reach(plan: Plan, order: list[Leg], low: Fraction) -> Fraction:
    top = Fraction(min(leg.high for leg in order))
    for one, two, lap in [(a, b, 0) for a, b in zip(order, order[1:])] + [(order[-1], order[0], plan.period)]:
        tilt = two.slope - one.slope
        room = one.base + plan.unit - two.base - lap
        if tilt * low > room:
            return low
        if tilt > 0:
            top = min(top, room / tilt)
    return top


def shortened(plan: Plan, order: list[Leg], low: Fraction, high: Fraction) -> list[Leg]:
    for skip in range(len(order)):
        fewer = order[:skip] + order[skip + 1:]
        if fewer and reach(plan, fewer, low) >= high:
            return shortened(plan, fewer, low, high)
    return order


def widest(plan: Plan, order: list[Leg], low: Fraction) -> tuple[Fraction, list[Leg]]:
    high = reach(plan, order, low)
    while high > low:
        fewer = shortened(plan, order, low, high)
        further = reach(plan, fewer, low)
        if further == high:
            return high, fewer
        order, high = fewer, further
    return high, order


def strips(plan: Plan) -> list[tuple[int, list[Leg]]]:
    if longest_idle(plan) > 1:
        raise ValueError("the schedule leaves a point unvisited for more than one unit of time")
    legs, marks = full_speed_legs(plan), strip_marks(moving_legs(plan), plan)
    orders = []
    for a, b in zip(marks, marks[1:]):
        middle = (a + b) / 2
        here = [leg for leg in legs if leg.low <= a and b <= leg.high]
        orders.append(sorted(here, key=lambda leg: leg.slope * middle + leg.base))
    low, out = Fraction(0), []
    while low < plan.length:
        fits = [order for order in orders if all(leg.low <= low < leg.high for leg in order)]
        high, order = max((widest(plan, order, low) for order in fits), key=lambda pair: (pair[0], -len(pair[1])))
        whole = min(high.numerator // high.denominator, plan.length)
        if whole <= low:
            raise ValueError(f"no whole-number strip starts at {low}")
        out.append((whole, shortened(plan, order, low, Fraction(whole))))
        low = Fraction(whole)
    return out


def lean_plan(name: str, plan: Plan) -> str:
    scale = lcm(*(int(v) for v in plan.speeds))
    paths = ",\n      ".join("[" + ", ".join(f"({t}, {x})" for t, x in path) + "]" for path in plan.paths)
    rows = ",\n    ".join(f"({high}, [" + ", ".join(f"({leg.agent}, {leg.index})" for leg in order) + "])" for high, order in strips(plan))
    agents = len(plan.paths)
    return (f"def {name} : Plan {agents} where\n  unit := {plan.unit}\n  period := {plan.period}\n  length := {plan.length}\n"
            f"  scale := {scale}\n  speed := ![{', '.join(str(int(v)) for v in plan.speeds)}]\n  path :=\n    ![{paths}]\n\n"
            f"def {name}Strips : List (ℤ × List (Fin {agents} × ℕ)) :=\n   [{rows}]\n\n"
            f"theorem {name}_checked : {name}.check {name}Strips = true := by decide +kernel\n")


if __name__ == "__main__":
    print("import Patrolling.Checker\n\nnamespace Patrolling\n")
    for pair in sys.argv[1:]:
        name, file = pair.split("=")
        print(lean_plan(name, load(Path(file))))
    print("end Patrolling")
