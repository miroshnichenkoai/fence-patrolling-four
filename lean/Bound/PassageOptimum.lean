import Bound.PassageRace
import Bound.MedianCrossing
import Bound.SingleAgentHorizon
import Bound.Partition
import Bound.ObservedBorder
import Bound.OrderedPairs.MedianTargets
import Bound.EqualLeaders

namespace Patrolling

open Passage

theorem four_agents_midpoint_range (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (vel : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (small : 3*d+4*a ≤ 3*b+3*c) (range : 2*d ≤ 2*a+b+c) : S.L ≤ (∑ i,S.v i)/2 := by
  rcases (S.v_nonneg 0).eq_or_lt with zero | pos
  · exact four_agents_of_zero_speed S h 0 zero.symm
  have ap : 0 < a := by simpa [vel] using pos
  have R : Passage.Rates S a b c d := ⟨vel,ap,ab,bc,cd⟩
  by_contra! gain
  have far : switchCost b c d < S.L := by
    have bv := atlas_harmonic_tangent b d (1/2) (ap.le.trans ab) (ap.le.trans (ab.trans (bc.trans cd)))
    have cv := atlas_harmonic_tangent c d (1/2) (ap.le.trans (ab.trans bc)) (ap.le.trans (ab.trans (bc.trans cd)))
    unfold switchCost
    linarith [R.total,range]
  obtain ⟨T,late,mid⟩ := R.midpoint h (Or.inr ⟨small,by linarith⟩) gain far (by linarith [R.total]) 6
  exact R.no_passage h range small gain T late mid

set_option maxHeartbeats 1500000 in
theorem four_agents_midpoint_bound (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (vel : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    2*S.L ≤ max (max (a+b+c+d) (2*d+7*a/3)) (max ((4*d+b+c)/2) (27*d/10)) := by
  let U := max (max (a+b+c+d) (2*d+7*a/3)) (max ((4*d+b+c)/2) (27*d/10))
  change 2*S.L ≤ U
  have limits : a+b+c+d ≤ U ∧ 2*d+7*a/3 ≤ U ∧ (4*d+b+c)/2 ≤ U ∧ 27*d/10 ≤ U := by
    have le : max (max (a+b+c+d) (2*d+7*a/3)) (max ((4*d+b+c)/2) (27*d/10)) ≤ U := le_rfl
    simp only [max_le_iff] at le
    tauto
  obtain ⟨total,margin,average,peak⟩ := limits
  rcases le_or_gt (4*a) (3*d) with low|high
  case inr => linarith [equal_leaders_envelope S h a b c d vel ab bc cd]
  have an : 0 ≤ a := by simpa [vel] using S.v_nonneg 0
  let x := max a (3*d-U)
  let y := max (max b (4*x/3)) (d-2*x)
  let z := max (max c y) (max (d+4*x/3-y) (2*d-2*x-y))
  have ax : a ≤ x := le_max_left ..
  have back : 3*d-U ≤ x := le_max_right ..
  have paid : x+b+c+d ≤ U ∧ 2*d+7*x/3 ≤ U ∧ 4*x ≤ 3*d := by
    unfold x; simp only [max_def]; split_ifs <;> (refine ⟨?_,?_,?_⟩ <;> linarith)
  obtain ⟨base,mid,xd⟩ := paid
  have by' : b ≤ y := (le_max_left ..).trans (le_max_left ..)
  have xy : 4*x/3 ≤ y := (le_max_right ..).trans (le_max_left ..)
  have yx : d-2*x ≤ y := le_max_right ..
  have yd : y ≤ d := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have cz : c ≤ z := (le_max_left ..).trans (le_max_left ..)
  have yz : y ≤ z := (le_max_right ..).trans (le_max_left ..)
  have gap : d+4*x/3-y ≤ z := (le_max_left ..).trans (le_max_right ..)
  have reach : 2*d-2*x-y ≤ z := (le_max_right ..).trans (le_max_right ..)
  have zd : z ≤ d := max_le (max_le cd yd) (max_le (by linarith) (by linarith))
  let w : Fin 4 → ℝ := ![x,y,z,d]
  have larger (i) : S.v i ≤ w i := by
    rw [vel]; fin_cases i <;> first | exact ax | exact by' | exact cz | exact le_rfl
  let T : Schedule 4 := { S with
    v := w
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (larger i) (abs_nonneg _)) }
  have limit := four_agents_midpoint_range T h x y z d rfl (by linarith) yz zd (by linarith)
    (by linarith)
  rw [Fin.sum_univ_four] at limit
  change S.L ≤ (x+y+z+d)/2 at limit
  have first : x+y+c+d ≤ U := by unfold y; simp only [max_def]; split_ifs <;> linarith
  have second : x+2*y+d ≤ U := by unfold y; simp only [max_def]; split_ifs <;> linarith
  unfold z at limit; simp only [max_def] at limit; split_ifs at limit <;> linarith

end Patrolling
