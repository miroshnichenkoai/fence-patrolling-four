import Bound.PairBorder
import Bound.CenteredGame

namespace Patrolling

noncomputable def atlasHarmonic (u v : ℝ) : ℝ := u*v/(u+v)

theorem atlas_harmonic_tangent (u v r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    atlasHarmonic u v ≤ r^2*u + (1-r)^2*v := ratio_le_tangent u v r hu hv

def atlasLeft : Fin 6 → Fin 4 := ![0,0,0,1,1,2]

def atlasRight : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

noncomputable def atlasCosts (a b c d : ℝ) : Fin 6 → ℝ :=
  ![max (b/2) (2*atlasHarmonic a b) + atlasHarmonic c d + atlasHarmonic d d,
    max (c/2) (2*atlasHarmonic a c) + atlasHarmonic b d + atlasHarmonic d d,
    max (d/2) (2*atlasHarmonic a d) + atlasHarmonic b d + atlasHarmonic c d,
    max (c/2) (2*atlasHarmonic b c) + atlasHarmonic a d + atlasHarmonic d d,
    max (d/2) (2*atlasHarmonic b d) + atlasHarmonic a d + atlasHarmonic c d,
    max (d/2) (2*atlasHarmonic c d) + atlasHarmonic a d + atlasHarmonic b d]

private theorem pair_swap (v : Fin 4 → ℝ) (W : ℝ) (i j : Fin 4) :
    pairBorderCost v W i j = pairBorderCost v W j i := by
  have he : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := by ext a; simp [and_comm]
  unfold pairBorderCost
  rw [he, max_comm (v i) (v j), add_comm (v i) (v j), show 2*v i*v j = 2*v j*v i by ring]

theorem atlas_costs_eq (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (e : Fin 6) :
    pairBorderCost ![a,b,c,d] d (atlasLeft e) (atlasRight e) = atlasCosts a b c d e ∧
    pairBorderCost ![a,b,c,d] d (atlasRight e) (atlasLeft e) = atlasCosts a b c d e := by
  rw [pair_swap _ d (atlasRight e) (atlasLeft e), and_self]
  have hU : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have eqpair (x y : ℝ) : 2*x*y/(x+y) = 2*atlasHarmonic x y := by unfold atlasHarmonic; ring
  fin_cases e <;> norm_num [atlasLeft,atlasRight,atlasCosts,pairBorderCost,hU,
    max_eq_right hab,max_eq_right hbc,max_eq_right hcd,max_eq_right (hab.trans hbc),
    max_eq_right (hbc.trans hcd),max_eq_right (hab.trans (hbc.trans hcd)),eqpair,atlasHarmonic] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem pair_alternatives : ∀ B : Finset (Fin 6),
    (∃ j k : Fin 6, j < k ∧ j ∈ B ∧ k ∈ B) ∨
    ∃ x y : Fin 4, x ≠ y ∧ ∀ e ∈ B,
      atlasLeft e ≠ x ∧ atlasRight e ≠ x ∧ atlasLeft e ≠ y ∧ atlasRight e ≠ y := by decide

private theorem index_for_pair : ∀ i j : Fin 4, i ≠ j → ∃ e : Fin 6,
    (atlasLeft e = i ∧ atlasRight e = j) ∨ (atlasLeft e = j ∧ atlasRight e = i) := by decide

theorem atlas_two_edges (S : Schedule 4) (h : Patrols S) (a b c d C : ℝ) (hv : S.v = ![a,b,c,d])
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hC : 1/2 ≤ C)
    (hL : C*(a+b+c+d) < S.L) :
    ∃ j k : Fin 6, j < k ∧ C*(a+b+c+d) < atlasCosts a b c d j ∧ C*(a+b+c+d) < atlasCosts a b c d k := by
  classical
  let U := C*(a+b+c+d)
  let bad := Finset.univ.filter (fun e => U < atlasCosts a b c d e)
  have mem (e : Fin 6) : e ∈ bad ↔ U < atlasCosts a b c d e := by simp [bad]
  rcases pair_alternatives bad with ⟨j,k,hjk,hj,hk⟩ | ⟨x,y,hxy,clear⟩
  · exact ⟨j,k,hjk,(mem j).1 hj,(mem k).1 hk⟩
  · exfalso
    apply (not_le_of_gt hL)
    refine four_agents_bound_of_pairs S h d U ?_ ?_ x y hxy ?_
    · intro i; fin_cases i <;> simp [hv] <;> linarith
    · rw [hv, Fin.sum_univ_four]
      change (a+b+c+d)/2 ≤ C*(a+b+c+d)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ a+b+c+d)]
    · intro i hi j hji
      obtain ⟨e, hindex⟩ := index_for_pair i j hji.symm
      obtain ⟨forward,backward⟩ := atlas_costs_eq a b c d hab hbc hcd e
      have he : pairBorderCost S.v d i j = atlasCosts a b c d e := by
        rw [hv]
        rcases hindex with ⟨hl,hr⟩ | ⟨hl,hr⟩
        · simpa only [hl,hr] using forward
        · simpa only [hl,hr] using backward
      rw [he]; by_contra! gt
      obtain ⟨lx,rx,ly,ry⟩ := clear e ((mem e).2 gt)
      rcases hindex with hidx | hidx <;> rcases hi with rfl | rfl <;> grind

theorem four_agents_bound_of_pair_obstructions (C : ℝ) (hC : 1/2 ≤ C) (S : Schedule 4) (h : Patrols S)
    (impossible : ∀ (T : Schedule 4), Patrols T → ∀ a b c d : ℝ, T.v = ![a,b,c,d] →
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → C*(a+b+c+d) < T.L →
      ∀ j k : Fin 6, j < k → C*(a+b+c+d) < atlasCosts a b c d j →
        C*(a+b+c+d) < atlasCosts a b c d k → False) :
    S.L ≤ C * ∑ i, S.v i := by
  let σ := Tuple.sort S.v
  let A := S.reindex σ
  have hp := h.reindex σ
  have ordered : Monotone A.v := Tuple.monotone_sort S.v
  let a := A.v 0
  let b := A.v 1
  let c := A.v 2
  let d := A.v 3
  have hv : A.v = ![a,b,c,d] := by funext i; fin_cases i <;> rfl
  have hab : a ≤ b := ordered (show (0:Fin 4) ≤ 1 by decide)
  have hbc : b ≤ c := ordered (show (1:Fin 4) ≤ 2 by decide)
  have hcd : c ≤ d := ordered (show (2:Fin 4) ≤ 3 by decide)
  have total : ∑ i, S.v i = a+b+c+d := by
    change ∑ i,S.v i = A.v 0+A.v 1+A.v 2+A.v 3
    rw [← Fin.sum_univ_four]
    exact (Equiv.sum_comp σ S.v).symm
  by_contra! hgain
  rw [total] at hgain
  have ha : 0 ≤ a := A.v_nonneg 0
  obtain ⟨j,k,hjk,hj,hk⟩ := atlas_two_edges A hp a b c d C hv ha hab hbc hcd hC hgain
  exact impossible A hp a b c d hv ha hab hbc hcd hgain j k hjk hj hk

end Patrolling
