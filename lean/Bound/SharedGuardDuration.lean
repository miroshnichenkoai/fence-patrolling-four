import Bound.SharedGuardPassage
import Bound.TwoWindowOwnership

namespace Patrolling

open Set

theorem pinned_guard_duration (S : Schedule 4) (h : Patrols S) (f m l r : Fin 4)
    (all : ∀ i, i=f ∨ i=m ∨ i=l ∨ i=r) (ne : f≠m)
    (total : ∑ i,S.v i=S.v f+S.v m+S.v l+S.v r)
    (order : S.v f ≤ S.v m) (gain : (∑ i,S.v i)/2<S.L)
    (s t : ℝ) (late : 0 ≤ s)
    (pins : ∀ u ∈ Ioo (s+1/2) (t-1/2), S.pos l u ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r u) :
    t-s ≤ 4-S.v f/S.v m := by
  by_contra! long
  rw [total] at gain
  obtain ⟨x,above,room⟩ := exists_between
    (show S.v l/2 < S.L-S.v r/2-(S.v f+S.v m)/2 by linarith)
  obtain ⟨y,wide,below⟩ := exists_between
    (show x+(S.v f+S.v m)/2 < S.L-S.v r/2 by linarith)
  let T := (s+t)/2
  have radius := div_nonneg (S.v_nonneg f) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (S.v_nonneg m))
  have gap : 4-2*(S.v f/(2*S.v m)) < t-s := by
    rwa [show 2*(S.v f/(2*S.v m))=S.v f/S.v m by simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply (show (S.v f+S.v m)/2 < y-x by linarith).not_ge
  apply exclusive_strip_horizon S (h.through (T+2)).closed f m ne order T x y
    (by dsimp [T]; linarith) (by linarith) (by linarith [S.v_nonneg l]) (by linarith [S.v_nonneg r])
  intro i u near hit
  have mid := pins u (by
    obtain ⟨lo,hi⟩ := abs_le.mp near
    dsimp [T] at lo hi
    constructor <;> linarith)
  rcases all i with eq|eq|eq|eq
  · exact Or.inl eq
  · exact Or.inr eq
  · rw [eq] at hit; linarith [hit.1,mid.1]
  · rw [eq] at hit; linarith [hit.2,mid.2]

theorem pair_endpoint_horizon (S : Schedule 4) (h : Patrols S) (f m l r : Fin 4)
    (all : ∀ i, i=f ∨ i=m ∨ i=l ∨ i=r) (ne : f≠m)
    (total : ∑ i,S.v i=S.v f+S.v m+S.v l+S.v r)
    (order : S.v f ≤ S.v m) (gain : (∑ i,S.v i)/2<S.L)
    (shortL : S.v l<S.L) (shortR : S.v r<S.L)
    (s t : ℝ) (late : 0 ≤ s) (long : 4-S.v f/S.v m < t-s) :
    ∃ i, (i=f ∨ i=m) ∧ ∃ w ∈ Ioo s t, S.pos i w=0 ∨ S.pos i w=S.L := by
  by_contra! no
  have choices (i w) (hw : w∈Ioo s t) (hit : S.pos i w=0 ∨ S.pos i w=S.L) : i=l ∨ i=r := by
    rcases all i with eq|eq|eq|eq
    · exact (hit.elim (no i (Or.inl eq) w hw).1 (no i (Or.inl eq) w hw).2).elim
    · exact (hit.elim (no i (Or.inr eq) w hw).1 (no i (Or.inr eq) w hw).2).elim
    · exact Or.inl eq
    · exact Or.inr eq
  apply long.not_ge
  rcases only_two_guard_pins S h l r shortL shortR s t late choices with pins|pins
  · exact pinned_guard_duration S h f m l r all ne total order gain s t late pins
  · exact pinned_guard_duration S h f m r l (fun i => by have := all i; tauto) ne
      (by rw [total]; ring) order gain s t late pins

end Patrolling
