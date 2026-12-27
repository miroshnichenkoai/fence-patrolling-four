import Bound.Exported.CenteredK3_2_4_5
import Bound.CenteredPackingOmit

namespace Patrolling

private theorem packing_245 (b c d : ℝ) (bn : 0 ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (i j k : ℕ) (budget : 2*i+4*j+5*k ≤ 11) :
    (i:ℝ)*b+(j:ℝ)*c+(k:ℝ)*d ≤ max (max (5*b) (3*b+d)) (max (b+c+d) (2*d)) := by
  let X := max (max (5*b) (3*b+d)) (max (b+c+d) (2*d))
  have p : 5*b ≤ X := (le_max_left ..).trans (le_max_left ..)
  have q : 3*b+d ≤ X := (le_max_right ..).trans (le_max_left ..)
  have r : b+c+d ≤ X := (le_max_left ..).trans (le_max_right ..)
  have s : 2*d ≤ X := (le_max_right ..).trans (le_max_right ..)
  change _ ≤ X
  have hi : i ≤ 5 := by omega
  have hj : j ≤ 2 := by omega
  have hk : k ≤ 2 := by omega
  interval_cases k <;> interval_cases j <;> interval_cases i <;> norm_num at budget <;> norm_num <;> linarith

theorem short_omission_bound (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (bc : b ≤ c) (cd : c ≤ d) :
    2*S.L ≤ max (max (5*b) (3*b+d)) (max (b+c+d) (2*d)) + 6*a := by
  have bn : 0 ≤ b := by simpa [v] using S.v_nonneg 1
  have result := centered_packing_omit_bound ![2,4,5] (by decide) (by decide) centered_k3_2_4_5_dead
    S h 0 (max (max (5*b) (3*b+d)) (max (b+c+d) (2*d))) (by
      intro n hn
      rw [v,Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hn
      change n 0*2+n 1*4+n 2*5 ≤ 11 at hn
      exact packing_245 b c d bn bc cd (n 0) (n 1) (n 2) (by omega))
  simpa [v] using result

end Patrolling
