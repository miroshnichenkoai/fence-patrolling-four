import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Plan, load, longest_idle


def delayed(plan: Plan, agent: int, ticks: int) -> Plan:
    paths = [[(t + ticks, x) for t, x in path] if n == agent else path for n, path in enumerate(plan.paths)]
    return plan._replace(paths=paths)


def main(file: Path, ticks: int) -> None:
    plan = load(file)
    print(f"{file.name}: one agent runs {Fraction(ticks, plan.unit)} late")
    for agent in range(len(plan.paths)):
        print(f"agent {'ABCDEF'[agent]}: longest idle time {longest_idle(delayed(plan, agent, ticks))}")


if __name__ == "__main__":
    main(Path(sys.argv[1]), int(sys.argv[2]))
