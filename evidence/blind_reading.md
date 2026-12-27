## 1. Mathematical translation

### Definitions

**Schedule.** Let \(k\in\mathbb N\), including zero, and let \(I_k=\{0,\ldots,k-1\}\) (the empty set when \(k=0\)).

A schedule for \(k\) agents consists of:

- A length \(L\in\mathbb R\).
- A speed function \(v:I_k\to\mathbb R\).
- A position function \(p:I_k\times\mathbb R\to\mathbb R\), where \(p_i(t)\) denotes agent \(i\)'s position at time \(t\).

These data must satisfy:

1. **Speed constraint:** For every \(i\in I_k\) and every \(s,t\in\mathbb R\),
   \[
   |p_i(s)-p_i(t)|\le v_i|s-t|.
   \]
2. **Confinement:** For every \(i\in I_k\) and every \(t\in\mathbb R\),
   \[
   0\le p_i(t)\le L.
   \]

**Patrols.** A schedule patrols its interval if, for every real \(x\) satisfying \(0\le x\le L\) and every real \(T\ge1\), there exist an agent \(i\in I_k\) and a real time \(t\) such that
\[
T-1\le t<T,\qquad p_i(t)=x.
\]

In other words, every point must be visited in every window \([T-1,T)\) ending at \(T\ge1\).

**PartitionOptimal.** For \(k\in\mathbb N\), partition optimality means that every schedule for \(k\) agents that patrols its interval satisfies
\[
L\le\frac12\sum_{i\in I_k}v_i.
\]

### The five theorems

**1. `partition_optimal_iff`.** For every \(k\in\mathbb N\),
\[
\operatorname{PartitionOptimal}(k)\iff k\le3.
\]

**2. `partition_attains`.** For every \(k\in\mathbb N\) with \(1\le k\), and every function \(v:I_k\to\mathbb R\) satisfying \(0\le v_i\) for every \(i\in I_k\), there exists a patrolling schedule whose speed function is exactly \(v\) and whose length is exactly
\[
L=\frac12\sum_{i\in I_k}v_i.
\]

**3. `four_agents_strong`.** There exists a patrolling schedule for four agents with
\[
(v_0,v_1,v_2,v_3)=(3,3,35,45),\qquad L=\frac{699}{16},
\]
such that, for every \(i\in I_4\) and every \(t\in\mathbb R\),
\[
p_i(t+43/10)=p_i(t).
\]

**4. `four_agents_simple`.** There exists a patrolling schedule for four agents with
\[
(v_0,v_1,v_2,v_3)=(1,1,2,4),\qquad L=\frac{1201}{300},
\]
such that, for every \(i\in I_4\) and every \(t\in\mathbb R\),
\[
p_i(t+2881/600)=p_i(t).
\]

**5. `distinct_speeds`.** For every \(k\in\mathbb N\) with \(4\le k\), there exists a patrolling schedule for \(k\) agents such that:

- \(0<v_i\) for every \(i\in I_k\).
- \(v_i\ne v_j\) whenever \(i\ne j\).
- Its length satisfies
  \[
  \frac12\sum_{i\in I_k}v_i<L.
  \]

## 2. The underlying problem

This appears to formalize the **fence patrolling problem with heterogeneous agent speeds**, specifically the partition-strategy conjecture, with maximum idle time normalized to one.

The partition strategy assigns each agent its own subinterval of length \(v_i/2\), which it traverses back and forth.

**The first theorem would settle the exact agent-count threshold: partitioning is universally optimal for at most three agents, but strictly better coordinated schedules exist for every number of agents from four onward.**

## 3. Potential loopholes and differences

| Issue | Consequence and significance |
|---|---|
| Unrestricted real parameters | Although \(L\) and speeds are declared as arbitrary reals, the schedule constraints eliminate most junk values. |
| Negative speeds | Impossible for any existing agent: taking \(s=0,t=1\) gives \(0\le\lvert p_i(0)-p_i(1)\rvert\le v_i\). No loophole. |
| Negative length | Impossible when \(k>0\), because confinement requires an inhabited interval. |
| \(k=0\) | Schedules exist for arbitrary \(L\), but patrol exactly when \(L<0\), because the interval is then empty. The upper bound holds since the empty sum is zero. Mathematically degenerate but harmless. |
| Zero speeds | Allowed and force stationary agents. They cannot cover a positive-length interval alone. The fifth theorem explicitly excludes them. |
| Zero length | For \(k>0\), every valid schedule of length zero patrols trivially. Harmless, including the all-zero speed case. |
| Speed limits | Speeds are upper bounds, not mandatory velocities. Waiting and slower movement are allowed. Inflating a speed only makes beating the bound harder. |
| Negative time | Motion constraints apply for all real times, but coverage only from time zero. Forward trajectories can be extended constantly into the past, so this imposes no extra restriction on ordinary forward patrols. |
| Half-open windows | The first window is \([0,1)\), so a first visit exactly at time \(1\) fails. Gaps of exactly one are permitted. This differs from open or closed windows, although the initial discrepancy with closed windows can be removed by shifting time forward. |
| Continuous coverage | Both spatial endpoints and every interior real point count. Windows slide continuously, not just at integer times. Sampling-based cheating is impossible. |
| Physical behavior | Lipschitz continuity rules out teleportation. Crossing, coinciding, instantaneous reversals, arbitrary initial positions and unrestricted acceleration are allowed. This is an idealized motion model. |
| Periodicity | The specified periods need not be fundamental periods. Only the two explicit examples require periodicity. |
| Quantifier strength | Failure of partition optimality means **some** speed vector beats partitioning, not every vector. No theorem determines the maximum achievable improvement. |

Finally, all five proofs are omitted (`sorry`). The file states these results; it does not establish their mathematical truth.
