import Bound.Exported.FastC1
import Bound.Exported.FastC2
import Bound.Exported.FastC3
import Bound.Exported.FastC4
import Bound.Exported.FastC5
import Bound.Exported.FastC6

namespace Patrolling

theorem fastC1_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 7) ≤ d)
    (hd1 : d ≤ (1 / 6)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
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
    exact fastC1_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastC2_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 6) ≤ d)
    (hd1 : d ≤ (1079 / 5880)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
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
    exact fastC2_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastC3_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (985 / 5741) ≤ d)
    (hd1 : d ≤ (966 / 5035)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots_in S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastC3_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastC4_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1977 / 10621) ≤ d)
    (hd1 : d ≤ (1 / 5)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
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
    exact fastC4_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastC5_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 5) ≤ d)
    (hd1 : d ≤ (142 / 611)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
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
    exact fastC5_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fastC6_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1241 / 5426) ≤ d)
    (hd1 : d ≤ (1 / 4)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
    (hv3 : S.v 3 = d) : S.L ≤ (1 + 3 * d) / 2 := by
  have hsum : ∑ i, S.v i = 1 + 3 * d := by
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]
    ring
  have key := odd_of_roots_in S h (hv1.trans hv2.symm) (hv1.trans hv3.symm) ((51 / 100) * (1 + 3 * d))
    (by rw [hsum]; linarith) ?_
  · rw [hsum] at key
    exact key
  · intro T hT hTv hL1 hL2 j hj
    rw [hsum] at hL1
    have e0 : T.v 0 = 1 := by rw [hTv]; exact hv0
    have e1 : T.v 1 = d := by rw [hTv]; exact hv1
    have e2 : T.v 2 = d := by rw [hTv]; exact hv2
    have e3 : T.v 3 = d := by rw [hTv]; exact hv3
    exact fastC6_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fast_mid (S : Schedule 4) (h : Patrols S) (d : ℝ) (hlo : (1 / 7) ≤ d) (hhi : d ≤ (1 / 4))
    (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d) (hv3 : S.v 3 = d) :
    S.L ≤ (1 + 3 * d) / 2 := by
  have hd0 : 0 < d := by linarith
  rcases le_or_gt d (1 / 6) with hc0 | hc0
  · exact fastC1_bound S h d hd0 (by linarith) hc0 hv0 hv1 hv2 hv3
  rcases le_or_gt d (1079 / 5880) with hc1 | hc1
  · exact fastC2_bound S h d hd0 (by linarith) hc1 hv0 hv1 hv2 hv3
  rcases le_or_gt d (966 / 5035) with hc2 | hc2
  · exact fastC3_bound S h d hd0 (by linarith) hc2 hv0 hv1 hv2 hv3
  rcases le_or_gt d (1 / 5) with hc3 | hc3
  · exact fastC4_bound S h d hd0 (by linarith) hc3 hv0 hv1 hv2 hv3
  rcases le_or_gt d (142 / 611) with hc4 | hc4
  · exact fastC5_bound S h d hd0 (by linarith) hc4 hv0 hv1 hv2 hv3
  exact fastC6_bound S h d hd0 (by linarith) (by linarith) hv0 hv1 hv2 hv3

end Patrolling
