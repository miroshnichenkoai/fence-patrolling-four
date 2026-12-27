import Bound.OrderedSlowRoster

namespace Patrolling

theorem clearance_from_cost (S : Schedule 4) (h : Patrols S) (m : Fin 4) (W U : ℝ)
    (cap : ∀ i, S.v i ≤ W) (mCost : ∀ j, j ≠ m → pairBorderCost S.v W m j ≤ U) (t : ℝ) (ht : 6 ≤ t) :
    S.L - max U ((∑ i, S.v i)/2) ≤ S.pos m t := by
  let x := S.pos m t
  let T := S.clip id x (S.inside m t).2
  have p : Patrols T := h.clip id (S.inside m t).2 (S.inside m t).1 (fun i _ _ none => (none i rfl).elim)
  have here : T.pos m t=0 := by change max x x-x=0; simp
  by_contra! hsmall
  have gain : (∑ i,T.v i)/2 < T.L := by
    change (∑ i,S.v i)/2 < S.L-S.pos m t; linarith [le_max_right U ((∑ i,S.v i)/2)]
  apply absent_of_no_outgoing T p gain m 6 (by norm_num) _ t ht here
  intro j hj
  rintro ⟨_,u,v,hu,huv,hgap,hm,hj',_⟩
  have H := pair_border_bound T p W cap m j hj.symm u v (by norm_num; exact hu)
    (abs_le.mpr ⟨by linarith,by linarith⟩) hm hj'
  change S.L-S.pos m t ≤ pairBorderCost S.v W m j at H
  linarith [mCost j hj,le_max_left U ((∑ i,S.v i)/2)]

end Patrolling
