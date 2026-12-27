# What was checked

All checks ran on 27 December 2026. The Lean checks ran on Linux (32 threads, 30 GB) in a fresh copy of `lean/`, with Mathlib already
downloaded. `lean_run.txt` and `bound/lean_run.txt` give the time and exit code of each.

| File | Check | Command |
|---|---|---|
| `build_tail.txt` | The project builds | `lake build Patrolling Challenge Solution` |
| `axioms.txt` | Axioms behind each theorem | `lake env lean Axioms.lean` |
| `comparator_report.json` | The proved statements are those of `Challenge.lean`; Lean's kernel and nanoda accept the proofs | `lake comparator --json` |
| `lean_run.txt` | `leanchecker` replays each of the 8 modules | `lake env leanchecker -v Patrolling.Main` and so on |
| `bound/build_tail.txt` | The library `Bound` builds from an empty build folder | `LEAN_NUM_THREADS=2 lake build Bound` |
| `bound/axioms.txt` | Axioms behind the four theorems on the limit | `lake env lean AxiomsBound.lean` |
| `bound/comparator_report.json` | The proved statements are those of `ChallengeBound.lean`; Lean's kernel and nanoda accept the proofs | `lake comparator --config=comparator-bound.json --json` |
| `bound/lean_run.txt` | `leanchecker` replays each of the 170 modules of `Bound` | `lake env leanchecker -v Bound.Main` and so on |
| `verify.txt` | Exact check of the three schedules | `python3 verify.py schedules/*.json` |
| `delay.txt` | One agent late or early by 0.01 | `python3 tools/delay.py schedules/four-strong.json 84`, then `-84` |
| `table_recheck_task.md`, `table_recheck.py`, `table_recheck.txt` | GPT 6.3 Astra got only the task file, which holds Table 1 of the paper, and wrote its own program (comments removed) | `python3 evidence/table_recheck.py` |
| `blind_prompt.txt`, `blind_reading.md` | GPT 6.3 Astra got only `Challenge.lean`, renamed, and said what it states | |
| `bound/Statement.lean`, `bound/blind_prompt.txt`, `bound/blind_reading.md` | The same for the limit, in a new session. `Statement.lean` joins the definitions of `Patrolling/Model.lean` and the statements of `ChallengeBound.lean` | |
| `literature.csv` | The 151 papers in OpenAlex that cite nine key papers of the area | |

GPT 6.3 Astra also found the first schedule, for speeds 1, 1, 2, 4, and proved the limit for four agents, so its reading of
those statements is not independent of the author of the proof. It did not take part in finding the schedule for 3, 3, 35, 45.

## Literature search

We searched OpenAlex, Semantic Scholar, arXiv and GitHub for later work on four or five agents and found none. In OpenAlex we
went through the titles of all 151 papers that cite nine key papers of the area. Of the 36 that are about patrolling, 21 have
an abstract there, and we read what those say about fences. The reference list of [6], published in 2025, has no title that
announces an answer.

Two web searches on 27 December 2026, for an upper bound for four agents and for a solution for four or five, found nothing
beyond the papers cited. They have no record file.

## Reviews

Claude Fable 5.2 reviewed the repository in several rounds, each by a fresh reader that saw only the repository and the source papers.
Rounds 1 to 3 came before the limit for four agents was added. Nobody has read the proof in `lean/Bound`. Only Lean and nanoda have checked it.

1. One reader checked the mathematics and Lean, another the text. They found no error in the mathematics or in Lean. Three
   things were corrected. The summary of later work stopped at the ratio 4/3 and missed that [5] goes near 2, an
   average in Figure 2 was 0.86 instead of 0.84, and the argument for pairwise different speeds was missing.
2. One reader checked everything and found no false claim. For the published upper bound for four agents, the paper
   now uses the 1.26 of Theorem 2.1 of [5], which is sharper than the 4/3 of its Lemma 2.2.
3. One reader checked everything again and found no false, unsupported or contradictory claim. The README now names the key `paths`.
4. One reader checked the limit. Theorem 2 in the paper says what the Lean statements say, and the numbers are right. Two
   simplifications in the idea of the proof and some unclear wording were corrected.
5. One reader checked the whole change. The paper called the 484 facts behind the case analysis linear inequalities, and this
   file did not say exactly what the blind reader had seen. Both were corrected.
6. One reader checked the whole change and found no false claim about the mathematics. The idea of the proof did not say that
   many of the bounds come from tables found by programs, and the record of times was incomplete. Both were corrected.
7. One reader checked the whole change and found no false claim about the mathematics. The README gave a memory limit without a
   record. This was corrected. The checks of Theorem 1 were repeated, because `lakefile.toml` had changed since.
8. One reader checked the whole change and found no false, unsupported, contradictory or misleading claim.
9. Four readers, one after another, checked a rewrite of the paper, the README and this file in shorter and plainer words. They
   found no false claim about the mathematics. Unclear wording was corrected. What each AI system did is described in the README and in
   `formalization.yaml`, not in the paper.

Numbers in brackets are the references of the paper.

No human referee has checked the proof, the statements or the paper.
