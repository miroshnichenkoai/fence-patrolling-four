import Bound.ThreeAgents

namespace Patrolling

open Set

theorem other_end_visitor_of_pair_budget (S : Schedule 3) {H : ℝ} (h : PatrolsThroughClosed S H)
    (hgain : (∑ i, S.v i)/2 < S.L) (z D : ℝ) (hz : 0 ≤ z) (hH : z+D ≤ H) (i : Fin 3)
    (hD : 3 ≤ D-1) (budget : max (S.v (i.succAbove 0)) (S.v (i.succAbove 1)) * (5-D) ≤
      (S.v (i.succAbove 0) + S.v (i.succAbove 1))/2) :
    ∃ j, j ≠ i ∧ ∃ t ∈ Icc z (z+D), S.pos j t=0 := by
  by_contra hn
  have pin (t : ℝ) (ht : t ∈ Icc (z+1/2) (z+D-1/2)) : S.pos i t ≤ S.v i/2 := by
    obtain ⟨j,u,hu,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (t+1/2) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : j=i := by
      by_contra hj
      exact hn ⟨j,hj,u,⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩,hit⟩
    subst j
    have du : |t-u| ≤ 1/2 := abs_le.2 ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have mov := (S.speed i t u).trans (mul_le_mul_of_nonneg_left du (S.v_nonneg i))
    rw [hit,sub_zero,abs_of_nonneg (S.inside i t).1] at mov
    linarith
  have hsum : ∑ j, S.v j = S.v i + ∑ j : Fin 2, S.v (i.succAbove j) := Fin.sum_univ_succAbove _ i
  have hrest := Finset.sum_nonneg (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => S.v_nonneg (i.succAbove j))
  let ε := (S.L - (∑ j, S.v j)/2)/2
  let x := S.v i/2 + ε
  have he : 0 < ε := by dsimp [ε]; linarith
  have hx : 0 ≤ x := by dsimp [x]; linarith [S.v_nonneg i]
  have hxL : x ≤ S.L := by dsimp [x,ε]; linarith only [hsum,hgain,hrest]
  let d := z+1/2
  let T := (S.shift d).clip i.succAbove x hxL
  have visit : PatrolsThroughClosed T (D-1) := by
    intro y hy V hV
    change y ∈ Icc 0 (S.L-x) at hy
    obtain ⟨j,t,ht,hjt⟩ := h (y+x) ⟨by linarith [hy.1],by linarith [hy.2]⟩ (V+d)
      ⟨by dsimp [d]; linarith [hV.1],by dsimp [d]; linarith [hV.2]⟩
    have hji : j ≠ i := by
      rintro rfl
      have hp := pin t ⟨by dsimp [d] at ht; linarith [ht.1,hV.1],by dsimp [d] at ht; linarith [ht.2,hV.2]⟩
      dsimp [x] at hjt
      linarith only [hy.1,hjt,hp,he]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
    refine ⟨k,t-d,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    change max (S.pos (i.succAbove k) (t-d+d)) x - x = y
    rw [sub_add_cancel,hjt,max_eq_left (by linarith [hy.1])]; ring
  have small := two_agents_through_time_closed T visit hD (by change max (S.v (i.succAbove 0)) (S.v (i.succAbove 1)) * (4-(D-1)) ≤ _; rwa [show 4-(D-1)=5-D by ring])
  change S.L-x ≤ (S.v (i.succAbove 0) + S.v (i.succAbove 1))/2 at small
  rw [Fin.sum_univ_two] at hsum
  dsimp [x,ε] at small
  linarith only [small,hsum,hgain]

theorem finite_arrival_between {k : ℕ} (S : Schedule k) {H : ℝ} (h : PatrolsThroughClosed S H)
    (x : ℝ) (hx : x ∈ Icc 0 S.L) (q i : Fin k) (hiq : i ≠ q) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ H) (hit : S.pos i s=x) (last : S.pos q t=x) :
    ∃ (j : Fin k) (u v : ℝ), j ≠ q ∧ s ≤ u ∧ u ≤ v ∧ v ≤ u+1 ∧ v ≤ t ∧ S.pos j u=x ∧ S.pos q v=x ∧
      ∀ a r, u < r → r < v → S.pos a r ≠ x := by
  obtain ⟨v,hv,hqv,first⟩ := S.first_visit q x s t ⟨t,⟨hst,le_rfl⟩,last⟩
  let A := Icc s v ∩ ⋃ j : Fin k, {r | j ≠ q ∧ S.pos j r=x}
  have hclosed : IsClosed A := by
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun j => ?_)
    by_cases hj : j=q
    · simp [hj]
    · simpa [hj] using S.isClosed_visits j x
  have hn : A.Nonempty := ⟨s,⟨le_rfl,hv.1⟩,mem_iUnion.2 ⟨i,hiq,hit⟩⟩
  have hbd : BddAbove A := ⟨v,fun _ hm => hm.1.2⟩
  let u := sSup A
  have hu : u ∈ A := hclosed.csSup_mem hn hbd
  obtain ⟨j,hj,hju⟩ := mem_iUnion.1 hu.2
  have quiet (a : Fin k) (r : ℝ) (hur : u < r) (hrv : r < v) : S.pos a r ≠ x := by
    intro he
    by_cases hq : a=q
    · subst a
      exact (not_le_of_gt hrv) (first r ⟨by linarith [hu.1.1],by linarith [hv.2]⟩ he)
    · have hr : r ∈ A := ⟨⟨by linarith [hu.1.1],hrv.le⟩,mem_iUnion.2 ⟨a,hq,he⟩⟩
      exact (not_le_of_gt hur) (le_csSup hbd hr)
  refine ⟨j,u,v,hj,hu.1.1,hu.1.2,?_,hv.2,hju,hqv,quiet⟩
  by_contra! hgap
  obtain ⟨a,r,hr,he⟩ := h x hx ((u+1+v)/2) ⟨by linarith [hu.1.1],by linarith [hv.2]⟩
  exact quiet a r (by linarith [hr.1]) (by linarith [hr.2]) he

end Patrolling
