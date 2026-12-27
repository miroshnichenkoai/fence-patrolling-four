import Bound.Exported.MidpointOmission
import Bound.MidpointKnots
import Bound.CenteredOmit

namespace Patrolling

theorem midpoint_omission (S : Schedule 4) (h : Patrols S) (f : Fin 4)
    {N n : ℕ} (hn : 0 < N) (w u : Fin 3 → ℕ) (hw : ∀ i, 0 < w i)
    (hu : ∀ i, 0 < u i) (half : ∀ i, w i ≤ 2*u i)
    (dead : ∀ s : CenteredState 3 N, ¬ MidSurvives N w u (.full N) n s)
    (t : ℝ) (pos : 0 < t) (pay : ∀ i, S.v (f.succAbove i) ≤ (w i:ℝ)*t) :
    2*S.L ≤ N*t+n*S.v f := by
  apply turning_omit_bound S h f n (N*t) (by positivity) (by positivity)
  intro T hp hv
  by_contra! extra
  let g (j : ℕ) := j*t
  have inc : StrictMono g := fun _ _ lt => mul_lt_mul_of_pos_right (by exact_mod_cast lt) pos
  obtain ⟨st,_,_,visit,move⟩ := centered_knot_motion (n:=n) g T hp inc
    (by simp [g]) (by linarith) hn
  apply dead (st ((n:ℝ)/2))
  apply midpoint_survives_centered_block st _ _ _ (fun z _ i =>
    ⟨Nat.zero_le _,Nat.le_of_lt_succ (st z i).isLt⟩) visit
  · apply move _ hw
    intro i j _
    rw [hv]
    simp only [g,Nat.cast_add]
    linarith only [pay i]
  · apply move _ hu
    intro i j _
    rw [hv]
    have width : (w i:ℝ) ≤ 2*(u i:ℝ) := by exact_mod_cast half i
    simp only [g,Nat.cast_add]
    linarith only [pay i,mul_le_mul_of_nonneg_right width pos.le]

theorem midpoint_omission_bound (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (vel : S.v=![a,b,c,d]) (t : ℝ) (pos : 0 < t)
    (hb : b ≤ 4*t) (hc : c ≤ 7*t) (hd : d ≤ 9*t) : 2*S.L ≤ 20*t+6*a := by
  have bound := midpoint_omission S h 0 (by decide) ![4,7,9] ![2,4,5]
    (by decide) (by decide) (by decide) Midpoint479.reject t pos (by
      intro i; rw [vel]; fin_cases i <;> norm_num [Fin.succAbove] <;> linarith)
  norm_num [vel] at bound
  exact bound

theorem wide_midpoint_omission_bound (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (vel : S.v=![a,b,c,d]) (t : ℝ) (pos : 0 < t)
    (hb : b ≤ 8*t) (hc : c ≤ 14*t) (hd : d ≤ 19*t) : 2*S.L ≤ 41*t+6*a := by
  have bound := midpoint_omission S h 0 (by decide) ![8,14,19] ![4,7,10]
    (by decide) (by decide) (by decide) Midpoint81419.reject t pos (by
      intro i; rw [vel]; fin_cases i <;> norm_num [Fin.succAbove] <;> linarith)
  norm_num [vel] at bound
  exact bound

end Patrolling
