import Bound.EndpointKeepers
import Bound.RosterMargins

namespace Patrolling

open Set

theorem shared_guard_clearance (S : Schedule 4) (hp : Patrols S) (a b f : Fin 4)
    (N : ℝ) (hN : 0 ≤ N)
    (owns0 : ∀ i u, N ≤ u → S.pos i u=0 → S.pos a u=0 ∨ S.pos f u=0)
    (ownsL : ∀ i u, N ≤ u → S.pos i u=S.L → S.pos b u=S.L ∨ S.pos f u=S.L)
    (gain : (∑ i, S.v i)/2 < S.L) (far : S.v f/2 < S.L)
    (w : ℝ) (hw : N+11/4 ≤ w) :
    S.L - (11/4)*S.v b ≤ S.pos b w := by
  by_contra! below
  let t := w-11/4
  have ht : N ≤ t := by dsimp [t]; linarith
  have miss (u : ℝ) (hu : u ∈ Icc t (t+11/2)) : S.pos b u < S.L := by
    have d : |u-w| ≤ 11/4 := abs_le.mpr ⟨by dsimp [t] at hu; linarith [hu.1],by dsimp [t] at hu; linarith [hu.2]⟩
    have move := (S.speed b u w).trans (mul_le_mul_of_nonneg_left d (S.v_nonneg b))
    linarith [le_abs_self (S.pos b u-S.pos b w)]
  have right (T : ℝ) (hT : T ∈ Icc (t+1) (t+11/2)) :
      ∃ u ∈ Ico (T-1) T, S.pos f u=S.L := by
    obtain ⟨i,u,hu,hit⟩ := hp S.L ⟨S.L_nonneg f,le_rfl⟩ T (by linarith [hT.1])
    have inB : u ∈ Icc t (t+11/2) := ⟨by linarith [hT.1,hu.1],hu.2.le.trans hT.2⟩
    exact ⟨u,hu,(ownsL i u (ht.trans inB.1) hit).resolve_left (miss u inB).ne⟩
  have pin (z : ℝ) (hz : z ∈ Icc (t+1/2) (t+5)) : 0 < S.pos f z := by
    obtain ⟨u,hu,hit⟩ := right (z+1/2) ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have d : |u-z| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have move := (S.speed f u z).trans (mul_le_mul_of_nonneg_left d (S.v_nonneg f))
    rw [hit] at move
    linarith [le_abs_self (S.L-S.pos f z)]
  apply gain.not_ge
  apply two_endpoint_keepers_nine_halves S hp a f (t+1/2) (by linarith)
  · intro T hT
    obtain ⟨i,u,hu,hit⟩ := hp 0 ⟨le_rfl,S.L_nonneg f⟩ T (by linarith [hT.1])
    have inB : u ∈ Icc (t+1/2) (t+5) := ⟨by linarith [hu.1,hT.1],by linarith [hu.2,hT.2]⟩
    have late : N ≤ u := by linarith [inB.1]
    exact ⟨u,hu,(owns0 i u late hit).resolve_right (pin u inB).ne'⟩
  · intro T hT
    exact right T ⟨by linarith [hT.1],by linarith [hT.2]⟩

end Patrolling
