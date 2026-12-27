import Bound.Confined

namespace Patrolling

theorem four_agents_pair_excursion_through (S : Schedule 4) {H : ℝ} (h : PatrolsThrough S H) (hH : 0 ≤ H)
    (i j : Fin 4) (hij : i ≠ j) (di dj : ℝ)
    (two : ∀ T : Schedule 2, PatrolsThrough T H → (∀ a, ∃ l, T.v a = S.v l) → T.v 0 + T.v 1 = (∑ a, S.v a) - S.v i - S.v j →
      T.L ≤ (T.v 0 + T.v 1)/2)
    (hi : ∀ s ∈ Set.Icc 0 H, ∀ t ∈ Set.Icc 0 H, |S.pos i s - S.pos i t| ≤ di)
    (hj : ∀ s ∈ Set.Icc 0 H, ∀ t ∈ Set.Icc 0 H, |S.pos j s - S.pos j t| ≤ dj) :
    S.L ≤ ((∑ a, S.v a) - S.v i - S.v j) / 2 + di + dj := by
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let j := i.succAbove q
  let v (a : Fin 2) := S.v (i.succAbove (q.succAbove a))
  let V := v 0 + v 1
  have hv : 0 ≤ V := add_nonneg (S.v_nonneg _) (S.v_nonneg _)
  have hsum : ∑ a, S.v a = S.v i + (S.v j + V) := by
    rw [Fin.sum_univ_succAbove S.v i, Fin.sum_univ_succAbove (fun a => S.v (i.succAbove a)) q, Fin.sum_univ_two]
  change S.L ≤ ((∑ a, S.v a) - S.v i - S.v j) / 2 + di + dj
  rw [hsum]
  by_contra! hbad
  let e := (S.L - (V / 2 + di + dj)) / 3
  have he : 0 < e := by dsimp [e]; linarith
  have hz : (0 : ℝ) ∈ Set.Icc 0 H := ⟨le_rfl,hH⟩
  have h0 : 0 ≤ dj := by simpa using hj 0 hz 0 hz
  obtain ⟨T, ht, htv, htL, hdist⟩ :=
    contract_span_through S h i hH di (V / 2 + dj + 2 * e) (by linarith) (by dsimp [e]; linarith) hi
  obtain ⟨U, hu, huv, huL, _⟩ :=
    contract_span_through T ht q hH dj (V / 2 + e) (by linarith) (by linarith)
      (fun s hs t hT => (hdist q s t).trans (hj s hs t hT))
  have h₀ : U.v 0 = v 0 := by rw [huv, htv]
  have h₁ : U.v 1 = v 1 := by rw [huv, htv]
  have hb := two U hu (fun a => ⟨_, by rw [huv,htv]⟩) (by rw [h₀,h₁,hsum]; dsimp [V]; ring)
  rw [h₀, h₁] at hb
  change U.L ≤ V / 2 at hb
  linarith

end Patrolling
