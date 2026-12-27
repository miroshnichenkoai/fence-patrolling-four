## 1. Definitions

### `Schedule` (a schedule for \(k\) agents)

For any natural number \(k\), including zero, a schedule consists of:

- A fence length \(L\in\mathbb R\).
- A speed bound \(v_i\in\mathbb R\) for each agent \(i\in\operatorname{Fin}(k)=\{0,\ldots,k-1\}\).
- A position function \(p_i:\mathbb R\to\mathbb R\) for each agent \(i\).

These data must satisfy both conditions:

1. **Speed constraint:** For every agent \(i\) and every \(s,t\in\mathbb R\),
   \[
   |p_i(s)-p_i(t)|\le v_i|s-t|.
   \]
2. **Containment:** For every agent \(i\) and every \(t\in\mathbb R\),
   \[
   0\le p_i(t)\le L.
   \]

### `Patrols` (successful guarding)

For any natural number \(k\), a schedule \(S\) for \(k\) agents patrols successfully if and only if

\[
\forall x\in[0,L],\quad
\forall T\in\mathbb R,\quad
T\ge1\implies
\exists i\in\operatorname{Fin}(k),\
\exists t\in[T-1,T):\ p_i(t)=x.
\]

Every fence point must be visited during every sliding unit-length time window starting at or after zero, including the left endpoint but excluding the right endpoint.

### `PartitionOptimal` (optimality of separate stretches)

For any natural number \(k\), this is the proposition that every schedule \(S\) for \(k\) agents satisfies

\[
\operatorname{Patrols}(S)\implies
L\le\frac{\sum_{i\in\operatorname{Fin}(k)}v_i}{2}.
\]

Write \(P=\frac12\sum_i v_i\). This is the partition benchmark: give each agent a separate stretch of length \(v_i/2\) and have it travel back and forth at its speed bound, completing a round trip every unit of time. A zero-speed agent stays put.

## 2. The four theorems

Each theorem quantifies over **every schedule for exactly four agents**, assuming that it patrols successfully. All agent indices below belong to \(\operatorname{Fin}(4)\).

### 1. `four_agents_limit`

\[
L\le\frac{81}{76}P.
\]

**Meaning:** Cooperation cannot guard more than approximately 6.58% extra fence compared with separate stretches.

### 2. `four_agents_lead`

\[
\exists i,\quad\forall j,\quad
j\ne i\implies L-P\le\frac{v_i-v_j}{2}.
\]

**Meaning:** Any improvement over separate stretches requires a uniquely fastest agent whose lead over the second fastest is at least twice the improvement.

More precisely, ordering the speed bounds with ties counted,

\[
v_{(1)}\ge v_{(2)}\ge v_{(3)}\ge v_{(4)},
\]

the statement is equivalent to

\[
L-P\le\frac{v_{(1)}-v_{(2)}}2.
\]

Choosing a fastest agent maximizes the minimum difference from the other agents. If \(L>P\), the existential witness must be uniquely fastest. If the two fastest are equally fast, \(L\le P\), so partitioning is optimal. A positive speed gap does not guarantee improvement.

### 3. `four_agents_three_equal_speeds`

For every agent \(j\) and every \(b\in\mathbb R\),

\[
(\forall i,\ i\ne j\implies v_i=b)
\implies L\le P.
\]

**Meaning:** If any three agents have equal speed bounds, separate stretches are optimal, regardless of whether the fourth agent is faster, slower or equally fast.

### 4. `four_agents_slow`

For every agent \(i\),

\[
L\le P+6v_i.
\]

**Meaning:** Cooperation can improve on separate stretches by at most six times the slowest agent's speed bound, so a stationary agent makes partitioning optimal.

## 3. Edge cases and potential loopholes

| Issue | What the formalization actually permits and whether it matters |
|---|---|
| Junk values | Real numbers have no NaN or infinities. Both schedule constraints are mandatory. No loophole. |
| Negative speeds | Impossible: taking \(s=0,t=1\) forces \(v_i\ge0\). |
| Zero speeds | Allowed, but force constant positions. Four stationary agents cannot patrol positive length. |
| Negative length | Impossible with any agent because containment would require \(0\le p_i(t)\le L<0\). |
| Zero length | Allowed. With at least one agent, everyone stays at zero and patrol succeeds trivially. All bounds hold. |
| Zero agents | The general definitions allow \(k=0\). Negative length makes patrol vacuously true because the fence is empty; nonnegative length makes patrol impossible. Irrelevant to the four theorems. |
| Division | All displayed divisions are real division, including \(81/76\). Nothing is truncated or rounded. |
| Negative time | Paths and constraints exist for all real times, but coverage is required only from time zero onward. Any valid forward path extends constantly before zero, so this imposes no effective extra restriction. |
| Half-open windows | A first visit at exactly \(1\) misses \([0,1)\). Visits exactly one unit apart are allowed. Windows slide continuously, not merely over integer times. |
| Speed versus motion | Speeds are upper bounds, not mandatory velocities. Waiting, instantaneous reversals, crossing and overlapping are allowed. Continuity follows from the speed constraint; teleportation is impossible. |
| Cheating on coverage | The schedule is fixed before choosing points and windows. Witnesses may vary, but every point requires an exact visit. Arbitrarily close approaches do not count. |
| Logical strength | These are conditional upper bounds, not claims that improvements exist or bounds are sharp. `PartitionOptimal` is defined, not asserted generally. All four proofs are omitted using `sorry`, so the file does not establish their mathematical truth. |