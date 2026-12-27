import Bound.EndpointSpeedClass
import Bound.Border

namespace Patrolling

theorem order_three_equal_paths (S : Schedule 4) (h : Patrols S) (f a b c : Fin 4)
    (fa : f≠a) (fb : f≠b) (fc : f≠c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (hab : S.v a = S.v b) (hbc : S.v b = S.v c) :
    ∃ T : Schedule 4, Patrols T ∧ T.v=S.v ∧ T.L=S.L ∧ (∀ t, T.pos f t=S.pos f t) ∧
      ∀ t, T.pos a t≤T.pos b t ∧ T.pos b t≤T.pos c t := by
  let A := S.sort2 a b hab
  let B := A.sort2 b c hbc
  let C := B.sort2 a b hab
  have pA : Patrols A := h.sort2 ab hab
  have pB : Patrols B := pA.sort2 bc hbc
  have pC : Patrols C := pB.sort2 ab hab
  have ordered (t : ℝ) : A.pos a t ≤ A.pos b t := by
    rw [S.sort2_pos_left a b hab t,S.sort2_pos_right ab hab t]
    exact (min_le_left ..).trans (le_max_left ..)
  have both (t : ℝ) : B.pos a t ≤ B.pos c t ∧ B.pos b t ≤ B.pos c t := by
    rw [A.sort2_pos_other ab ac hbc t,A.sort2_pos_left b c hbc t,A.sort2_pos_right bc hbc t]
    exact ⟨(ordered t).trans (le_max_left ..),(min_le_left ..).trans (le_max_left ..)⟩
  have fixed (t : ℝ) : C.pos f t = S.pos f t :=
    (B.sort2_pos_other fa fb hab t).trans ((A.sort2_pos_other fb fc hbc t).trans (S.sort2_pos_other fa fb hab t))
  refine ⟨C,pC,rfl,rfl,fixed,fun t => ⟨?_,?_⟩⟩
  · rw [B.sort2_pos_left a b hab t,B.sort2_pos_right ab hab t]
    exact (min_le_left ..).trans (le_max_left ..)
  · rw [B.sort2_pos_right ab hab t,B.sort2_pos_other ac.symm bc.symm hab t]
    exact max_le (both t).1 (both t).2

end Patrolling
