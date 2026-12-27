import Bound.PairExcursion

namespace Patrolling

open Set

theorem two_endpoint_keepers_nine_halves (S : Schedule 4) (h : Patrols S) (a b : Fin 4) (u : ℝ)
    (hu : 0 ≤ u) (left : ∀ T ∈ Icc (u+1) (u+9/2), ∃ t ∈ Ico (T-1) T, S.pos a t=0)
    (right : ∀ T ∈ Icc (u+1) (u+9/2), ∃ t ∈ Ico (T-1) T, S.pos b t=S.L) :
    S.L ≤ (∑ i,S.v i)/2 := by
  let R := S.shift (u+1/2)
  have close (i : Fin 4) (x : ℝ)
      (owner : ∀ T ∈ Icc (u+1) (u+9/2), ∃ t ∈ Ico (T-1) T, S.pos i t=x)
      (s : ℝ) (hs : s ∈ Icc 0 (7/2 : ℝ)) : |R.pos i s-x| ≤ S.v i/2 := by
    obtain ⟨t,ht,hit⟩ := owner (s+u+1) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have d : |s+(u+1/2)-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have lim := (S.speed i (s+(u+1/2)) t).trans (mul_le_mul_of_nonneg_left d (S.v_nonneg i))
    rw [hit] at lim
    change |S.pos i (s+(u+1/2))-x| ≤ _
    linarith
  have lo (s : ℝ) (hs : s ∈ Icc 0 (7/2 : ℝ)) : R.pos a s ≤ S.v a/2 := by
    simpa [abs_of_nonneg (R.inside a s).1] using close a 0 left s hs
  have hi (s : ℝ) (hs : s ∈ Icc 0 (7/2 : ℝ)) : S.L-S.v b/2 ≤ R.pos b s := by
    have d := close b S.L right s hs
    linarith [(abs_le.mp d).1]
  have rmax (t : ℝ) : R.pos b t ≤ S.L := (R.inside b t).2
  rcases eq_or_ne a b with rfl | hne
  · obtain ⟨s,hs,eq⟩ := right (u+2) ⟨by linarith,by linarith⟩
    have hn := lo (s-(u+1/2)) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    change S.pos a _ ≤ _ at hn
    rw [sub_add_cancel,eq] at hn
    linarith [Finset.single_le_sum (s := Finset.univ) (f := S.v) (fun i _ => S.v_nonneg i) (Finset.mem_univ a)]
  · have key := four_agents_pair_excursion_through R ((h.shift (by linarith : 0 ≤ u+1/2)).through (7/2))
        (by norm_num) a b hne (S.v a/2) (S.v b/2) (fun T hp _ _ => two_agents_through_seven_halves_closed T hp.closed)
        (fun s hs t ht => abs_le.mpr ⟨by linarith [lo t ht,(R.inside a s).1], by linarith [lo s hs,(R.inside a t).1]⟩)
        (fun s hs t ht => abs_le.mpr ⟨by linarith [hi s hs,rmax t], by linarith [hi t ht,rmax s]⟩)
    change S.L ≤ ((∑ i,S.v i)-S.v a-S.v b)/2 + S.v a/2 + S.v b/2 at key
    linarith

end Patrolling
