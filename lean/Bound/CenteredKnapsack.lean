import Bound.CenteredKnots

namespace Patrolling

open Set

private def packingValues {k : ℕ} (w : Fin k → ℕ) (v : Fin k → ℝ) (n : ℕ) : Set ℝ :=
  {z | ∃ c : Fin k → ℕ, (∑ i, c i*w i) ≤ n ∧ z = ∑ i, (c i : ℝ)*v i}

private theorem packing_zero {k : ℕ} (w : Fin k → ℕ) (v : Fin k → ℝ) (n : ℕ) :
    0 ∈ packingValues w v n := ⟨fun _ => 0, by simp, by simp⟩

private theorem packing_limit {k : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (v : Fin k → ℝ)
    (hv : ∀ i, 0 ≤ v i) (n : ℕ) {z : ℝ} (hz : z ∈ packingValues w v n) : z ≤ n*∑ i, v i := by
  obtain ⟨c,cap,rfl⟩ := hz
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have cost := Finset.single_le_sum (s := Finset.univ) (f := fun j => c j*w j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hc : c i ≤ n := (Nat.le_mul_of_pos_right _ (hw i)).trans (cost.trans cap)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hv i)

theorem exists_knots_of_packings {k N : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N)
    (v : Fin k → ℝ) (hv : ∀ i, 0 ≤ v i) (L B : ℝ) (hbad : B < L)
    (cap : ∀ c : Fin k → ℕ, (∑ i, c i*w i) ≤ N → (∑ i, (c i:ℝ)*v i) ≤ 2*B) :
    ∃ g : ℕ → ℝ, StrictMono g ∧ g 0=0 ∧ g N/2<L ∧ ∀ i j, j+w i≤N → v i ≤ g (j+w i)-g j := by
  let P := packingValues w v
  let F (j : ℕ) := sSup (P j)
  have bdd (j : ℕ) : BddAbove (P j) := ⟨_,fun _ hy => packing_limit w hw v hv j hy⟩
  have nonempty (j : ℕ) : (P j).Nonempty := ⟨0, packing_zero ..⟩
  have fmono : Monotone F := by
    intro j l hj
    apply csSup_le (nonempty j)
    rintro z ⟨c,hc,rfl⟩
    exact le_csSup (bdd l) ⟨c,hc.trans hj,rfl⟩
  have fzero : F 0 = 0 := by
    apply le_antisymm _ (le_csSup (bdd 0) (packing_zero ..))
    apply csSup_le (nonempty 0)
    intro z hz
    simpa using packing_limit w hw v hv 0 hz
  have step (i : Fin k) (j : ℕ) : F j ≤ F (j+w i) - v i := by
    apply csSup_le (nonempty j)
    rintro z ⟨c,hc,rfl⟩
    let c' (l : Fin k) := c l + if l=i then 1 else 0
    have hcost : ∑ l, c' l*w l = (∑ l, c l*w l)+w i := by
      simp [c',add_mul,Finset.sum_add_distrib,ite_mul]
    have he : ∑ l, (c' l:ℝ)*v l = (∑ l, (c l:ℝ)*v l)+v i := by
      simp [c',add_mul,Finset.sum_add_distrib,ite_mul,Nat.cast_ite]
    have hval : (∑ l, (c l:ℝ)*v l)+v i ∈ P (j+w i) := ⟨c', by rw [hcost]; omega, he.symm⟩
    linarith [le_csSup (bdd _) hval]
  have hFN : F N ≤ 2*B := csSup_le (nonempty N) (fun _ ⟨c,hc,he⟩ => he ▸ cap c hc)
  let ε := (L-B)/(N:ℝ)
  have hNr : (0:ℝ)<N := by exact_mod_cast hN
  have hε : 0<ε := div_pos (sub_pos.mpr hbad) hNr
  let g (j:ℕ) := F j+j*ε
  have hg : StrictMono g := by
    intro j l hj
    exact add_lt_add_of_le_of_lt (fmono hj.le) (mul_lt_mul_of_pos_right (by exact_mod_cast hj) hε)
  have span : g N/2 < L := by
    have he : (N:ℝ)*ε = L-B := by dsimp [ε]; field_simp
    dsimp [g]; linarith
  refine ⟨g,hg,by simp [g,fzero],span,?_⟩
  intro i j _
  dsimp [g]; push_cast
  nlinarith only [step i j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (w i)) hε.le]

theorem centered_bound_of_packings_through {k N d : ℕ} (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hN : 0 < N)
    (dead : ∀ s : CenteredState k N, ¬ CenteredSurvives N w d s) (S : Schedule k) (h : PatrolsThrough S d)
    (B : ℝ) (cap : ∀ c : Fin k → ℕ, (∑ i, c i*w i) ≤ N → (∑ i, (c i:ℝ)*S.v i) ≤ 2*B) : S.L ≤ B := by
  by_contra! hbad
  obtain ⟨g,hg,h0,span,gap⟩ := exists_knots_of_packings w hw hN S.v S.v_nonneg S.L B hbad cap
  obtain ⟨s,hs⟩ := exists_survives_of_knots_through w g S h hg h0 span hN hw gap
  exact dead s hs

end Patrolling
