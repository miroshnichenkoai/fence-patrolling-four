from fractions import Fraction as F
from itertools import combinations, pairwise
from math import ceil, floor
from typing import NamedTuple

PERIOD = 36120
UNIT = 8400
LENGTH = F("43.6875")
NEW_LENGTH = F("43.6876")

TRACKS: dict[str, tuple[int, str]] = {
    "A": (3, "0:0 4200:1.5 8400:0 9380:0 17255:2.8125 18305:2.8125 "
             "26180:0 27720:0 31920:1.5 36120:0"),
    "B": (3, "280:40.875 8155:43.6875 10675:43.6875 14875:42.1875 "
             "19075:43.6875 23275:42.1875 27475:43.6875 35350:40.875 36400:40.875"),
    "C": (35, "280:1.5 4330:18.375 4406:18.375 8498:1.325 18305:42.1875 "
              "18535:42.1875 22585:25.3125 26635:42.1875 36400:1.5"),
    "D": (45, "-245:43.6875 4480:18.375 9205:43.6875 9625:43.6875 17780:0 "
              "22505:25.3125 27230:0 27720:0 35875:43.6875"),
}


class Crossing(NamedTuple):
    low: F
    high: F
    slope: F
    intercept: F


class Wait(NamedTuple):
    position: F
    start: int
    duration: int


def read_tracks() -> tuple[list[Crossing], list[Wait]]:
    crossings: list[Crossing] = []
    waits: list[Wait] = []
    for agent, (limit, data) in TRACKS.items():
        points = [(int(t), F(x)) for t, x in (p.split(":") for p in data.split())]
        if points[-1] != (points[0][0] + PERIOD, points[0][1]):
            raise ValueError(f"{agent}: track does not close after one period")
        peak = F(0)
        for (t, x), (u, y) in pairwise(points):
            if u <= t:
                raise ValueError(f"{agent}: non-increasing ticks {t}, {u}")
            peak = max(peak, abs(y - x) * UNIT / (u - t))
            if x == y:
                waits.append(Wait(x, t, u - t))
            else:
                slope = (u - t) / (y - x)
                crossings.append(Crossing(min(x, y), max(x, y), slope, t - slope * x))
        positions = [x for _, x in points]
        low, high = min(positions), max(positions)
        print(f"{agent}: peak={peak}, exceeds={peak > limit}, range=[{low}, {high}], "
              f"outside={low < 0 or high > LENGTH}")
    return crossings, waits


def breakpoints(crossings: list[Crossing]) -> list[F]:
    cuts = {F(0), LENGTH}
    for c in crossings:
        cuts.update((c.low, c.high))
    for a, b in combinations(crossings, 2):
        left, right = max(a.low, b.low), min(a.high, b.high)
        m, q = a.slope - b.slope, a.intercept - b.intercept
        if left >= right or m == 0:
            continue
        low, high = sorted((m * left + q, m * right + q))
        for k in range(ceil(low / PERIOD), floor(high / PERIOD) + 1):
            cuts.add((k * PERIOD - q) / m)
    return sorted(cuts)


def max_gap(x: F, crossings: list[Crossing], waits: list[Wait]) -> F:
    times = [(c.slope * x + c.intercept) % PERIOD for c in crossings if c.low <= x <= c.high]
    blocks = [(t, t) for t in times]
    for w in waits:
        if w.position == x:
            start = F(w.start % PERIOD)
            blocks.append((start, start + w.duration))
    if not blocks:
        raise ValueError(f"No visits at x={x}")
    end = max(stop for _, stop in blocks) - PERIOD
    longest = F(0)
    for start, stop in sorted(blocks):
        longest = max(longest, start - end)
        end = max(end, stop)
    return longest


def main() -> None:
    crossings, waits = read_tracks()
    cuts = breakpoints(crossings)
    gaps = {x: max_gap(x, crossings, waits) for x in cuts}
    worst = max(gaps.values())
    for x, gap in gaps.items():
        print(f"x={x}: {gap} ticks")
    for left, right in pairwise(cuts):
        active = [c for c in crossings if c.low <= left and right <= c.high]
        limits = (max_gap(left, active, []), max_gap(right, active, []))
        print(f"({left}, {right}): limiting gaps {limits[0]}, {limits[1]} ticks")
        worst = max(worst, *limits)
    print(f"Supremum: {worst} ticks = {worst / UNIT} time units")
    print(f"Every half-open unit window covered: {worst <= UNIT}")
    farthest = max(c.high for c in crossings)
    print(f"Added interval ({LENGTH}, {NEW_LENGTH}] visited: {farthest > LENGTH}")


if __name__ == "__main__":
    main()
