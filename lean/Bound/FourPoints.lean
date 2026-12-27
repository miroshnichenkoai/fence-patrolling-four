import Bound.Partition
import Bound.Exported.FastA
import Bound.Exported.FastMid
import Bound.Exported.FastThird
import Bound.Exported.FastHalf
import Bound.Exported.Slow

namespace Patrolling

theorem one_fast (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1 / 4)
    (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d) (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  rcases le_total d (1 / 7) with hd7 | hd7
  · have hsum : ∑ i, S.v i = 1 + 3 * d := by
      rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
      ring
    have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) (51 / 100 * (1 + 3 * d))
      (by rw [hsum]; linarith) ?_
    · rw [hsum] at key
      exact key
    · intro T hT hTv hL1 hL2 j hj
      rw [hsum] at hL1
      have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
      have e1 : T.v 1 = d := by rw [hTv]; exact hv1
      have e2 : T.v 2 = d := by rw [hTv]; exact hv2
      have e3 : T.v 3 = d := by rw [hTv]; exact hv3
      exact fastA_noRoot T hT d hd0 hd0.le hd7 e0 e1 e2 e3 hL1 hL2 j hj
  · exact fast_mid S h d hd7 hd1 hv0 hv1 hv2 hv3

theorem one_slow (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hv0 : S.v 0 = d) (hv1 : S.v 1 = 1) (hv2 : S.v 2 = 1) (hv3 : S.v 3 = 1) : S.L ≤ (3 + d) / 2 := by
  have hsum : ∑ i, S.v i = 3 + d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) (51 / 100 * (3 + d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = d := by rw [hTv]; exact hv0
    have e1 : T.v 1 = 1 := by rw [hTv]; exact hv1
    have e2 : T.v 2 = 1 := by rw [hTv]; exact hv2
    have e3 : T.v 3 = 1 := by rw [hTv]; exact hv3
    exact slow_noRoot T hT d hd0 hd0.le hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem Schedule.le_of_scale {k : ℕ} (S : Schedule k) {x B : ℝ} (hx : 0 < x)
    (hB : (S.scale (1 / x) (one_div_pos.mpr hx).le).L ≤ B) : S.L ≤ x * B := by
  have h1 : 1 / x * S.L ≤ B := hB
  have h2 := mul_le_mul_of_nonneg_left h1 hx.le
  rwa [← mul_assoc, mul_one_div_cancel hx.ne', one_mul] at h2

theorem four_agents_three_equal (S : Schedule 4) (h : Patrols S) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : a ≤ b ∨ a = 2 * b ∨ a = 3 * b ∨ 4 * b ≤ a)
    (hv0 : S.v 0 = a) (hv1 : S.v 1 = b) (hv2 : S.v 2 = b) (hv3 : S.v 3 = b) : S.L ≤ (a + 3 * b) / 2 := by
  have ha' := ha.ne'
  have hb' := hb.ne'

  have hTb := h.scale (one_div_pos.mpr hb)
  have hTa := h.scale (one_div_pos.mpr ha)
  have vb : ∀ i : Fin 4, ∀ y : ℝ, S.v i = y → (S.scale (1 / b) (one_div_pos.mpr hb).le).v i = y / b := by
    intro i y hy
    show 1 / b * S.v i = y / b
    rw [hy]
    ring
  have va : ∀ i : Fin 4, ∀ y : ℝ, S.v i = y → (S.scale (1 / a) (one_div_pos.mpr ha).le).v i = y / a := by
    intro i y hy
    show 1 / a * S.v i = y / a
    rw [hy]
    ring
  rcases hr with hs | h2 | h3 | hf
  ·
    have e0 := vb 0 a hv0
    have e1 := vb 1 b hv1
    have e2 := vb 2 b hv2
    have e3 := vb 3 b hv3
    rw [div_self hb'] at e1 e2 e3
    have hd1 : a / b ≤ 1 := by rw [div_le_iff₀ hb]; linarith
    have key := S.le_of_scale hb (one_slow _ hTb (a / b) (div_pos ha hb) hd1 e0 e1 e2 e3)
    have e : b * ((3 + a / b) / 2) = (a + 3 * b) / 2 := by field_simp; ring
    rw [e] at key
    exact key
  ·
    have e0 := va 0 a hv0
    have e1 := va 1 b hv1
    have e2 := va 2 b hv2
    have e3 := va 3 b hv3
    rw [div_self ha'] at e0
    have hd : b / a = 1 / 2 := by rw [h2]; field_simp
    have key := S.le_of_scale ha (fast_half _ hTa (b / a) hd.ge hd.le e0 e1 e2 e3)
    have e : a * ((1 + 3 * (b / a)) / 2) = (a + 3 * b) / 2 := by field_simp
    rw [e] at key
    exact key
  ·
    have e0 := va 0 a hv0
    have e1 := va 1 b hv1
    have e2 := va 2 b hv2
    have e3 := va 3 b hv3
    rw [div_self ha'] at e0
    have hd : b / a = 1 / 3 := by rw [h3]; field_simp
    have key := S.le_of_scale ha (fast_third _ hTa (b / a) hd.ge hd.le e0 e1 e2 e3)
    have e : a * ((1 + 3 * (b / a)) / 2) = (a + 3 * b) / 2 := by field_simp
    rw [e] at key
    exact key
  ·
    have e0 := va 0 a hv0
    have e1 := va 1 b hv1
    have e2 := va 2 b hv2
    have e3 := va 3 b hv3
    rw [div_self ha'] at e0
    have hd1 : b / a ≤ 1 / 4 := by rw [div_le_iff₀ ha]; linarith
    have key := S.le_of_scale ha (one_fast _ hTa (b / a) (div_pos hb ha) hd1 e0 e1 e2 e3)
    have e : a * ((1 + 3 * (b / a)) / 2) = (a + 3 * b) / 2 := by field_simp
    rw [e] at key
    exact key

end Patrolling
