import Bound.RosterProbeChain
import Bound.GuardConditions
import Bound.RosterGame
import Bound.AllowedRoster
import Bound.RosterKnots
import Bound.Exported.Roster2334
import Bound.MetricBoard
import Bound.Partition
import Bound.Confined
import Bound.EqualGuardOptimum
import Bound.SlowStar

namespace Patrolling

def EndpointWitness (v : Fin 4 → ℝ) (L : ℝ) (g o : Fin 4) : Prop :=
  ∃ (T : Schedule 4) (N : ℝ), Patrols T ∧ T.v=v ∧ T.L=L ∧ 0≤N ∧
    (∀ i t, N≤t → T.pos i t=0 → i=g ∨ i=3) ∧ (∀ i t, N≤t → T.pos i t=T.L → i=o ∨ i=3)

theorem EndpointWitness.chain {v : Fin 4 → ℝ} {L : ℝ} {g o : Fin 4} (w : EndpointWitness v L g o)
    (m : Fin 4) (all : ∀ i, i=m ∨ i=g ∨ i=o ∨ i=3) (diff : g≠3) (U p B D A : ℝ)
    (gain : U<L) (part : (∑ i,v i)/2<L) (p0 : 0≤p) (p1 : p≤1) (b0 : 0≤B) (d0 : 0≤D) (a0 : 0≤A)
    (cross : 1≤B+D) (guard : p+1/2≤B+A) (shared : 3/2-p≤D+A) :
    ChainConditions U (v m) (v g) (v o) (v 3) p B D A := by
  obtain ⟨S,N,h,rfl,rfl,n0,left,right⟩ := w
  exact roster_chain_conditions S h m g o 3 all diff N U p B D A n0 gain part p0 p1 b0 d0 a0 cross guard shared left right

theorem EndpointWitness.cross_guard {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2) (U R : ℝ)
    (gain : U<L) (hr : 1≤R) : GuardConditions U (v 0) (v 2) (v 1) (v 3) R 0 := by
  obtain ⟨S,N,h,rfl,rfl,n0,left,right⟩ := w
  exact guard_conditions_of_rosters S h 0 2 1 3 (by decide) (by rw [Fin.sum_univ_four]; ring) N n0
    (Or.inl ⟨left,right⟩) U gain R 0 (by norm_num) (by norm_num) (by linarith)

private theorem EndpointWitness.packing {v : Fin 4 → ℝ} {L : ℝ} {g o : Fin 4} (w : EndpointWitness v L g o)
    {N depth : ℕ} (weights : Fin 4 → ℕ) (pos : ∀ i,0<weights i) (n0 : 0<N)
    (cap : CenteredBox 4) (shape : ∀ i, (cap i).1≤1 ∧ 2*N-1≤(cap i).2)
    (leftOK : ∀ i, i=g ∨ i=3 → (cap i).1=0) (rightOK : ∀ i, i=o ∨ i=3 → 2*N≤(cap i).2)
    (dead : ∀ s : CenteredState 4 N, cap.contains s → ¬CenteredSurvivesWithin N weights cap depth s)
    (U : ℝ) (pack : ∀ n : Fin 4 → ℕ, (∑ i,n i*weights i)≤N → (∑ i,(n i:ℝ)*v i)≤2*U) : L≤U := by
  obtain ⟨S,t,h,rfl,rfl,late,left,right⟩ := w
  exact centered_bound_of_packings_within weights pos n0 cap shape dead S h t late
    (fun i z hz hit => leftOK i (left i z hz hit)) (fun i z hz hit => rightOK i (right i z hz hit)) U pack

set_option maxHeartbeats 0 in
theorem EndpointWitness.pack_2334 {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ha : 0≤a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    2*U<6*a ∨ 2*U<4*c ∨ 2*U<3*d := by
  by_contra! no
  obtain ⟨h0,h1,h2⟩ := no
  have bound (i j k : ℕ) (budget : 2*i+3*j+4*k≤12) :
      (i:ℝ)*a+(j:ℝ)*c+(k:ℝ)*d≤2*U := by
    have hi : i ≤ 6 := by omega
    have hj : j ≤ 4 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases k <;> interval_cases j <;> interval_cases i <;> norm_num at budget <;> norm_num <;> linarith
  apply gain.not_ge
  apply w.packing ![2,3,3,4] (by decide) (by decide) rosterCells_2334 (by decide) (by decide) (by decide) roster_2334_dead U
  intro n hn
  rw [Fin.sum_univ_four] at hn ⊢
  change n 0*2+n 1*3+n 2*3+n 3*4≤12 at hn
  change (n 0:ℝ)*a+(n 1:ℝ)*b+(n 2:ℝ)*c+(n 3:ℝ)*d≤_
  have h := bound (n 0) (n 1+n 2) (n 3) (by omega)
  push_cast at h
  nlinarith only [h,mul_le_mul_of_nonneg_left bc (Nat.cast_nonneg (n 1) : (0:ℝ) ≤ n 1)]

end Patrolling
