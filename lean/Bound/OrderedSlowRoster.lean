import Bound.AllowedRoster
import Bound.OneOdd

namespace Patrolling

theorem simultaneous_border_bound (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (hv : S.v = ![a,b,c,d]) (ha : 0≤a) (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (t : ℝ) (ht : 6≤t)
    (hits : S.pos 0 t=0 ∧ S.pos 1 t=0) : S.L ≤ b/2 + atlasHarmonic c d + d/2 := by
  let A : Finset (Fin 4) := {0,1}
  have cap (i : Fin 4) : S.v i ≤ d := by rw [hv]; fin_cases i <;> simp <;> linarith
  have hcomp : Aᶜ = {2,3} := by decide
  have hn : (Aᶜ.card : ℝ)=2 := by rw [hcomp]; norm_num
  have hin (i : Fin 4) (hi : i∈A) : S.wmax i (t+1/2) ≤ b/2 := by
    have H : i=0 ∨ i=1 := by simpa [A] using hi
    have e : S.pos i t=0 := H.elim (fun h0 => h0 ▸ hits.1) (fun h1 => h1 ▸ hits.2)
    have hh := S.wmax_le_of_visit i e (t+1/2)
    rw [sub_self,abs_zero,add_zero,zero_add,hv] at hh
    rcases H with rfl | rfl <;> norm_num at hh <;> linarith
  apply le_of_forall_pos_le_add
  intro ε he
  have H := border_chain S h (S.L_nonneg 0) d cap (ε/3) (by linarith) Aᶜ.card A (t+1/2) (b/2) rfl
    (by linarith) hin (by rw [hn]; linarith)
  rw [hcomp, Finset.sum_pair (by decide : (2:Fin 4) ≠ 3),hv] at H
  have ds := ratio_self d (by linarith)
  unfold atlasHarmonic
  norm_num at H
  linarith

end Patrolling
