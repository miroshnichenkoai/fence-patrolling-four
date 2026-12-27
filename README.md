# Four patrollers can beat splitting the fence

![Four agents splitting the fence and following the new schedule](assets/patrol.gif)

The animation repeats after one period of the new schedule, 4.3 units of time. The top row jumps at that moment, because its
own period is 1.

Four agents with top speeds 3, 3, 35 and 45 guard a fence. Every point must be visited in every unit of time. If each
agent keeps its own stretch, they guard a fence of length 43. With the schedule in this repository they guard 43.6875.

Czyzowicz, Gąsieniec, Kosowski and Kranakis conjectured in 2011 that splitting is always best. Kawamura and Kobayashi
proved it for three agents, refuted it for six and left four and five open. Later work showed that very large teams can
guard almost twice as much. It did not say where splitting first fails. The schedule answers that question. **Splitting is
optimal for all speeds exactly when there are at most three agents.** The whole statement is proved in Lean 4.

The second result is a limit on the gain. The schedule beats splitting by 1.6%, and **no four agents, whatever their
speeds, can beat splitting by more than 6.6%**. The published bound allows 26%. The limit of 6.6% is proved in Lean 4 too.

Two independent kernels accept both proofs. A literature search found neither result in earlier work. The paper has not
been peer reviewed yet.

The paper is [paper/paper.pdf](paper/paper.pdf). It has 7 pages, and two tables in it are enough to check the schedule by hand.

## Check it yourself

This takes a second and needs only Python 3.10 or later:

```
python3 verify.py schedules/*.json
```

The script works in exact fractions. It checks that nobody exceeds a top speed, and computes the longest time any point
of the fence waits. It should print a longest idle time of 1 for all three files.

To check the statements on splitting in Lean, install [elan](https://github.com/leanprover/elan) and run:

```
cd lean
lake exe cache get
lake build Patrolling Challenge Solution
lake env lean Axioms.lean
```

With Mathlib already in place, the build took under 3 minutes on a 32-thread machine. The last command should list only
`propext`, `Classical.choice` and `Quot.sound`. To compare the proved statements with
the ones in `Challenge.lean` and check them with a second kernel, run `lake comparator --json`. It needs `nanoda_bin` on
the path.

The proof of the limit is much larger, so it is a separate library:

```
LEAN_NUM_THREADS=2 lake build Bound
lake env lean AxiomsBound.lean
lake comparator --config=comparator-bound.json --json
```

On the same machine, which has 30 GB of memory, the build took 36 minutes and peaked at 26 GB, so do not raise the number
of threads there. The comparator took another 35 minutes and up to 17 GB.

## What is proved

The statements on splitting are in [lean/Challenge.lean](lean/Challenge.lean), 10 lines of definitions and 5 theorems. Read
that file first, because no tool checks that the definitions mean what this page says. The statements on the limit are in
[lean/ChallengeBound.lean](lean/ChallengeBound.lean), 4 theorems. They import the same definitions from
`lean/Patrolling/Model.lean`.

| Theorem | Statement |
|---|---|
| `partition_optimal_iff` | Splitting is optimal for all choices of k speeds if and only if k ≤ 3 |
| `partition_attains` | By splitting, k agents guard a fence of half their total speed |
| `four_agents_strong` | Speeds 3, 3, 35, 45 guard a fence of length 699/16 with period 43/10 |
| `four_agents_simple` | Speeds 1, 1, 2, 4 guard a fence of length 1201/300 with period 2881/600 |
| `distinct_speeds` | For every k ≥ 4 some positive, pairwise different speeds beat splitting |
| `four_agents_limit` | Four agents guard at most 81/76 times what splitting gives |
| `four_agents_lead` | Four agents gain at most half the difference between the two highest speeds |
| `four_agents_three_equal_speeds` | If three of four speeds are equal, splitting is optimal |
| `four_agents_slow` | Four agents gain at most six times the lowest speed |

## Files

| File | Purpose |
|---|---|
| `verify.py` | Exact checker for a schedule, standard library only |
| `schedules/` | The two new schedules for four agents and the known one for six, used as a control |
| `lean/Patrolling/Model.lean` | The definitions |
| `lean/Patrolling/Checker.lean` | Turns any periodic schedule and a table of strips into a proof |
| `lean/Patrolling/Tables.lean` | The three schedules and their strips, written by `tools/certificate.py` |
| `lean/Patrolling/ThreeAgents.lean` | The theorem of Kawamura and Kobayashi for three agents, with `Tools.lean` and `SingleAgentHorizon.lean` |
| `lean/Patrolling/Extend.lean` | Splitting, and adding more agents on stretches of their own |
| `lean/Patrolling/Main.lean` | The other theorems |
| `lean/Bound/Main.lean` | The theorems on the limit for four agents |
| `lean/Bound/` | Their proof, 170 files. The 58 files in `Exported/` and `RenewalArithmetic.lean` were written by programs |
| `tools/strip_table.py` | Prints Table 2 of the paper: `python3 tools/strip_table.py schedules/four-strong.json` |
| `tools/delay.py` | One agent runs 84 ticks, or 0.01, late: `python3 tools/delay.py schedules/four-strong.json 84` |
| `evidence/` | Output of every check, 27 December 2026, and the list of papers searched |
| `paper/` | Text, figures and the script that builds the PDF |

## Checking another schedule

A schedule is a JSON file with `speeds`, `unit`, `period`, `length` and `paths`. For each agent, `paths` has a list of
`[time, position]` pairs where its motion changes. The first and the last pair are one period apart. Times and positions
are whole numbers, both multiplied by `unit`. With `unit` 8400, time 8400 is one unit and position 366975 is 43.6875.
`speeds` are not multiplied. `verify.py` takes any such file. `tools/certificate.py` writes the Lean table for it:

```
python3 tools/certificate.py simple=schedules/four-simple.json strong=schedules/four-strong.json \
  sixKnown=schedules/six-kawamura-kobayashi.json > lean/Patrolling/Tables.lean
```

## Reproducing the paper

```
pip install -r paper/requirements.txt
cd paper/figures && for f in figure1 figure2 figure3 animation; do python3 $f.py; done
cd .. && python3 build.py
```

`build.py` needs `pandoc` and Google Chrome on macOS.

## Notes

- A gain of 1.6% is the largest found here for four agents. The limit proved here allows up to 6.6%.
- The schedule tolerates no delay. If any one agent runs 0.01 late, some point waits 1.01.
- The search that led to the schedule is not included. The proof does not depend on it.

## Credits

- **Artem Miroshnichenko** chose the problem, required a proof that a machine can check, and directed the work. The question
  which speeds beat splitting and which do not, asked after the first schedule, led to the larger gain.
- **GPT 6.3 Astra and Claude Opus** found the schedules and wrote the proofs. Each checked the other's results.
