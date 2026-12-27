# Four patrollers can beat splitting the fence

Artem Miroshnichenko, 27 December 2026

Repository: https://github.com/miroshnichenkoai/fence-patrolling-four

## Abstract

Several agents with different top speeds guard a fence. Every point of it must be visited at least once in every unit of time. The obvious plan is **splitting**: each agent guards its own stretch, proportional to its speed. Agents with top speeds v₁, ..., vₖ then guard a fence of length (v₁ + ... + vₖ)/2.

In 2011 Czyzowicz, Gąsieniec, Kosowski and Kranakis conjectured that no plan guards more. Kawamura and Kobayashi proved this for three agents, refuted it for six, and left four and five agents open. Later work showed that very large teams can guard almost twice as much. It remained unknown where splitting first fails.

**Four agents can beat splitting.** With top speeds 3, 3, 35 and 45 they guard a fence of length 43.6875. Splitting gives 43, so the **gain** is 1.6%. Any further agent can take a stretch of its own, so larger teams can beat splitting too. **Splitting is optimal for all speeds exactly when there are at most three agents.**

**Four agents never gain more than 6.6%, whatever their speeds.** The published bound allows 26%.

The statement on splitting, the three-agent case included, and the limit of 6.6% are proved in Lean 4, and two independent proof-checking kernels accept the proofs. The schedule can also be checked by hand from two short tables. To the best of our knowledge the answer for four and five agents and the limit of 6.6% are new. No human referee has checked them yet.

## 1. The schedule

![Figure 1](figures/figure1.png)

*Figure 1. Four agents that split the fence (left) and that follow our schedule (right), during 4.3 units of time. Top speeds: A 3, B 3, C 35, D 45. The red band is the part of the longer fence that splitting does not reach.*

**The two fast agents share almost the whole fence.** D comes down from the top end to 18.375, returns to the top and then crosses to the bottom. There it makes the mirror image of this trip, up to 25.3125, back down and across. C makes a similar trip in the opposite phase. Each short trip of D ends where a short trip of C ends, at almost the same moment, so the middle of the fence is visited from both sides.

**The two slow agents cover the ends.** C never reaches either end of the fence. A and B move within 2.8125 of the ends and visit the points there that the fast agents would leave unvisited for too long.

The schedule repeats every 4.3 units of time. An agent either moves at its top speed or stands still.

## 2. Why can splitting be beaten?

![Figure 2](figures/figure2.png)

*Figure 2. The longest time each point waits between visits. The limit is 1.*

**Splitting visits many points too often.** A point may wait up to 1, but in the middle of every stretch it waits only 0.5. Averaged over the fence, the longest wait is 0.75 of what is allowed. In our schedule it is 0.84.

**Our agents turn less often.** Right after a turn an agent passes the points it has just visited, and those visits help little. When the fence is split, each agent turns twice per unit of time. Here each turns six times in 4.3 units, or 1.4 times per unit. This works only if the visits of different agents interleave exactly.

## 3. Checking it by hand

Table 1 lists where each agent changes its motion. Times are in ticks, 8400 to the unit, and one period is 36120 ticks. Between two listed moments an agent moves in a straight line. A2 is the second leg of A, from its second listed moment to its third.

*Table 1. The schedule: tick, then position.*

|Agent|Moments|
|---|---|
|A|(0, 0) (4200, 1.5) (8400, 0) (9380, 0) (17255, 2.8125) (18305, 2.8125) (26180, 0) (27720, 0) (31920, 1.5) (36120, 0)|
|B|(280, 40.875) (8155, 43.6875) (10675, 43.6875) (14875, 42.1875) (19075, 43.6875) (23275, 42.1875) (27475, 43.6875) (35350, 40.875) (36400, 40.875)|
|C|(280, 1.5) (4330, 18.375) (4406, 18.375) (8498, 1.325) (18305, 42.1875) (18535, 42.1875) (22585, 25.3125) (26635, 42.1875) (36400, 1.5)|
|D|(-245, 43.6875) (4480, 18.375) (9205, 43.6875) (9625, 43.6875) (17780, 0) (22505, 25.3125) (27230, 0) (27720, 0) (35875, 43.6875)|

**Nobody exceeds its top speed.** For example, D1 covers 25.3125 in 4725 ticks, or 0.5625 units, which is exactly speed 45.

**No point waits longer than 1.** Cut the fence into the ten strips of Table 2. Each listed leg crosses its whole strip. As the point moves along the strip, the time between two consecutive crossings changes linearly, so it is largest at an edge of the strip. It is therefore enough to check the waits at the edges. That takes 142 crossing times, read off Table 1 by proportion, and as many subtractions. The last wait in a row runs from the last leg to the first leg one period later. If no two consecutive visits are more than 1 apart, every time window of length 1 contains a visit.

*Table 2. The ten strips.*

|Strip|Legs used, in order of time|Longest wait, lower edge|Longest wait, upper edge|
|---|---|---:|---:|
|0 to 1.325|A2 A4 D5 A6 D8 A9|1|1|
|1.325 to 1.5|A2 C4 A4 D5 A6 D8 A9|1|1|
|1.5 to 2.8125|C3 C4 A4 A6 D6 D8 C8|1|1|
|2.8125 to 18.375|C3 C4 D4 D5 D6 D8 C8|1|341/350|
|18.375 to 21.1875|D1 D2 C4 D4 D5 D6 D8 C8|55/56|1|
|21.1875 to 22.5|D1 D2 C4 D4 D5 D6 C8 D8|1|1|
|22.5 to 25.3125|D1 D2 D4 C4 D5 D6 C8 D8|1|55/56|
|25.3125 to 40.875|D1 D2 D4 C4 C7 C8 D8|119/120|1|
|40.875 to 42.1875|B1 D2 D4 C4 C7 C8 B7|1|1|
|42.1875 to 43.6875|B1 D4 B3 B5 B7 D8|1|1|

![Figure 3](figures/figure3.png)

*Figure 3. The fourth strip. All waits are at most 1 at both edges, hence everywhere between them.*

Some legs that cross a strip are not listed, because the check does not need them. Leaving a visit out can only make a wait look longer.

## 4. From four agents to every number

**Theorem 1.** Splitting the fence is optimal for all choices of k speeds if and only if k ≤ 3. For every k ≥ 4 there are positive, pairwise different speeds for which it is not optimal.

- **More than four agents.** Give an extra agent of speed w its own stretch of length w/2 at the end of the fence. Both the guarded length and half the total speed grow by w/2, so the guarded length stays 0.6875 above what splitting gives.
- **Different speeds.** The two equal speeds are not essential. Raise the top speed of B to 3.25 and keep the schedule. Splitting then guards only 0.125 more, so the schedule still guards 0.5625 more than splitting. Further agents get speeds 1/2, 1/4, 1/8 and so on.
- **Three agents or fewer.** This is the theorem of Kawamura and Kobayashi. We follow their case analysis and prove it again in Lean.

|Agents|Is splitting optimal for all speeds?|Source|
|---|---|---|
|1|yes|elementary|
|2|yes|Czyzowicz et al., 2011|
|3|yes|Kawamura and Kobayashi, 2012|
|**4, 5**|**no**|**this paper**|
|6 or more|no|Kawamura and Kobayashi, 2012|

In Lean the first sentence of Theorem 1 reads:

```lean
def PartitionOptimal (k : ℕ) : Prop :=
  ∀ S : Schedule k, Patrols S → S.L ≤ (∑ i, S.v i) / 2

theorem partition_optimal_iff (k : ℕ) : PartitionOptimal k ↔ k ≤ 3
```

`Patrols` is the definition of Kawamura and Kobayashi. It says that every point is visited in every window [T - 1, T) with T ≥ 1. Schedules need not be periodic. Time in Lean runs over all real numbers. A schedule that starts at time 0 extends to the past by standing still, so this makes no difference.

## 5. How much can four agents gain?

**Theorem 2.** Let four agents with top speeds v₁, v₂, v₃, v₄ guard a fence of length L, and let P = (v₁ + v₂ + v₃ + v₄)/2 be the length that splitting gives. Then:

1. L ≤ 81/76 · P, so the gain is at most 6.6%.
2. L - P is at most half the difference between the two highest speeds. If two agents share the highest speed, splitting is optimal.
3. If three of the four speeds are equal, splitting is optimal.
4. L - P is at most six times the lowest speed.

**The best possible gain for four agents therefore lies between 1.6%, which our schedule reaches, and 6.6%.** Parts 2 to 4 narrow down the speeds that can reach it. One agent must be faster than all others, and the slowest one must not be too slow.

**Idea of the proof.** Suppose a schedule beats splitting. Then at each end of the fence, again and again, two different agents visit the end within one unit of time. Around that moment these two cannot be far from the end, and the other two must guard most of the rest. This gives an upper bound on L for each pair of agents. Similar arguments give bounds when two or three speeds are close and when an agent passes the middle of the fence. If one agent is very slow, the theorem for three agents limits what the others can do without it. Many of these bounds are themselves proved from large tables that programs found. A computer search then found 484 small facts about the speeds and a case analysis that combines them. Lean checks each fact by linear arithmetic. Together they show that no four speeds satisfy all these bounds once L is above 81/76 · P.

**No one has read this proof. Lean and nanoda, a second proof checker, accept it.** It has 241 thousand lines of Lean, most of them written by programs, and we have no version to read by hand. The four parts are stated in `lean/ChallengeBound.lean`.

## 6. How was it checked?

|Check|Result|
|---|---|
|Lean 4 builds the proofs of Theorems 1 and 2 from an empty build folder|passed, no `sorry`, only the three standard axioms|
|`lake comparator`: the proved statements are the published ones, accepted by Lean's kernel and by nanoda, a separate kernel written in Rust|accepted, five theorems for Theorem 1 and four for Theorem 2|
|`leanchecker` replays every module|8 of 8 and 170 of 170|
|`verify.py`, exact fractions, shares no code with Lean|longest wait exactly 1|
|GPT 6.3 Astra writes its own exact program from Table 1 alone|longest wait exactly 1, the same ten strips|
|Lean and `verify.py` on the known six-agent example of Kawamura and Kobayashi|accepted, length 7/2 against 41/12, as published|

The output of every check is in `evidence/`. The Lean part contains a general checker. From a periodic schedule in whole numbers and a table of strips it makes a proof that the schedule guards its fence.

## 7. How the larger gain was found

The first four-agent schedule that beat splitting was for speeds 1, 1, 2, 4. It guards 1201/300, slightly more than 4, a gain of 0.083%.

The larger gain came from a numerical search that adjusts the turning points of a schedule by linear programming. The largest gain it reached is about 1.6%. Moving to nearby whole speeds, 3, 3, 35, 45, and recovering exact fractions gave the schedule of Section 1.

**The search alone cannot be trusted.** For speeds 7.5, 7.5, 70, 100 it once reported a gain of 12%. The exact check found points that nobody visits. No result here depends on floating-point output.

## 8. Related work

The problem and the conjecture are from [1]. The definitions, the three-agent theorem, the six-agent example and the open question about four and five agents are from [2].

**Larger teams gain more.** Measured against splitting, the known schedules went from 42/41 with six agents [2] to ratios near 25/24 [3], near 4/3 [4] and finally near 2 [5]. No team can reach 2, because an agent of speed v covers at most length v per unit of time and has to turn around. Those schedules need many agents.

**The published upper bounds for a given team are from [5] too.** By its Theorem 2.1 four agents never guard more than about 1.26 times what splitting gives, and with our speeds 3, 3, 35, 45 never more than 47.8125. Theorem 2 lowers these numbers to 1.066 and 45.83. Our schedule reaches 43.6875, a ratio of 699/688 or about 1.016. The words "true for up to four agents" in [5] concern a different problem, agents that circle a closed fence in one direction.

**We found no later work on four or five agents** in OpenAlex, Semantic Scholar, arXiv and GitHub. A web search found no better upper bound for four. We could not open two surveys, [6] and [7], or the 2016 thesis of A. Ghosh, and did not search Google Scholar.

## 9. Limits

- The gain is small, and we do not know the best one. The largest we found for four agents is 1.6%, and Theorem 2 allows up to 6.6%.
- The schedule tolerates no delay. If any one of the four agents runs 0.01 late, some point waits exactly 1.01.
- The agents are ideal. They are points, pass through each other and turn instantly.
- Not every set of speeds admits a gain. For equal speeds splitting is optimal for every k [1, 2]. Theorem 2 gives more cases for four agents.
- No tool checks that the Lean definitions mean what we say. They take ten lines in `lean/Challenge.lean`. Please read them.

## References

1. J. Czyzowicz, L. Gąsieniec, A. Kosowski, E. Kranakis. Boundary patrolling by mobile agents with distinct maximal speeds. ESA 2011, LNCS 6942, 701-712. [doi](https://doi.org/10.1007/978-3-642-23719-5_59)
2. A. Kawamura, Y. Kobayashi. Fence patrolling by mobile agents with distinct speeds. Distributed Computing 28, 147-154, 2015; first at ISAAC 2012. [doi](https://doi.org/10.1007/s00446-014-0226-3), [arXiv:1407.8194](https://arxiv.org/abs/1407.8194)
3. A. Dumitrescu, A. Ghosh, C. D. Tóth. On fence patrolling by mobile agents. Electronic Journal of Combinatorics 21(3), P3.4, 2014. [doi](https://doi.org/10.37236/4063), [arXiv:1401.6070](https://arxiv.org/abs/1401.6070)
4. A. Kawamura, M. Soejima. Simple strategies versus optimal schedules in multi-agent patrolling. Theoretical Computer Science 839, 195-206, 2020. [doi](https://doi.org/10.1016/j.tcs.2020.07.037)
5. B. Haeupler, F. Kuhn, A. Martinsson, K. Petrova, P. Pfister. Optimal strategies for patrolling fences. ICALP 2019, LIPIcs 132, 144. [arXiv:1809.06727](https://arxiv.org/abs/1809.06727)
6. A. Kawamura. Perpetual scheduling under frequency constraints. In Algorithmic Foundations for Social Advancement, Springer, 353-361, 2025. [doi](https://doi.org/10.1007/978-981-96-0668-9_23)
7. J. Czyzowicz, K. Georgiou, E. Kranakis. Patrolling. In Distributed Computing by Mobile Entities, LNCS 11340, 371-400, 2019. [doi](https://doi.org/10.1007/978-3-030-11072-7_15)
8. L. de Moura, S. Ullrich. The Lean 4 theorem prover and programming language. CADE 2021, 625-635. [doi](https://doi.org/10.1007/978-3-030-79876-5_37)
9. The mathlib Community. The Lean mathematical library. CPP 2020, 367-381. [doi](https://doi.org/10.1145/3372885.3373824)
