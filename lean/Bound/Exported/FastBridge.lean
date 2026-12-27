import Bound.Exported.FastW1
import Bound.Exported.FastW2
import Bound.Exported.FastW3
import Bound.Exported.FastW4

namespace Patrolling

theorem fastW1_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1649 / 5873) ≤ d)
    (hd1 : d ≤ (2378 / 8119)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastW1_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastW2_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (881 / 3039) ≤ d)
    (hd1 : d ≤ (1280 / 4289)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastW2_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastW3_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1977 / 6667) ≤ d)
    (hd1 : d ≤ (305 / 996)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastW3_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastW4_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1189 / 3927) ≤ d)
    (hd1 : d < (1 / 3)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastW4_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fast_bridge (S : Schedule 4) (h : Patrols S) (d : ℝ) (hlo : (2 / 7) ≤ d) (hhi : d < (1 / 3))
    (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d) (hv3 : S.v 3 = d) :
    S.L ≤ (1 + 3 * d) / 2 := by
  have hd0 : 0 < d := by linarith
  rcases le_or_gt d (2378 / 8119) with hc0 | hc0
  · exact fastW1_bound S h d hd0 (by linarith) hc0 hv0 hv1 hv2 hv3
  rcases le_or_gt d (1280 / 4289) with hc1 | hc1
  · exact fastW2_bound S h d hd0 (by linarith) hc1 hv0 hv1 hv2 hv3
  rcases le_or_gt d (305 / 996) with hc2 | hc2
  · exact fastW3_bound S h d hd0 (by linarith) hc2 hv0 hv1 hv2 hv3
  exact fastW4_bound S h d hd0 (by linarith) (by linarith) hv0 hv1 hv2 hv3

end Patrolling
