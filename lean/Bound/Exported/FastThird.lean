import Bound.Exported.FastT1

namespace Patrolling

theorem fastT1_bound (S : Schedule 4) (h : Patrols S) (d : ℝ) (hd0 : 0 < d) (hdm : (1 / 3) ≤ d)
    (hd1 : d ≤ (1 / 3)) (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d)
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
    exact fastT1_noRoot T hT d hd0 hdm hd1 e0 e1 e2 e3 hL1 hL2 j hj

theorem fast_third (S : Schedule 4) (h : Patrols S) (d : ℝ) (hlo : (1 / 3) ≤ d) (hhi : d ≤ (1 / 3))
    (hv0 : S.v 0 = 1) (hv1 : S.v 1 = d) (hv2 : S.v 2 = d) (hv3 : S.v 3 = d) :
    S.L ≤ (1 + 3 * d) / 2 := by
  have hd0 : 0 < d := by linarith
  exact fastT1_bound S h d hd0 (by linarith) (by linarith) hv0 hv1 hv2 hv3

end Patrolling
