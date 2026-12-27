import Bound.Peeling

namespace Patrolling

theorem fin4_others (c d : Fin 4) (hcd : c ≠ d) :
    ∃ a b : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ ∀ j : Fin 4, j = a ∨ j = b ∨ j = c ∨ j = d := by
  revert c d
  decide

theorem two_off_ends (S : Schedule 4) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (hL : (∑ i, S.v i) / 2 < S.L)
    (c d : Fin 4) (hcd : c ≠ d) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (hc : ∀ s, t₀ ≤ s → S.pos c s ≠ 0 ∧ S.pos c s ≠ S.L)
    (hd : ∀ s, t₀ ≤ s → S.pos d s ≠ 0 ∧ S.pos d s ≠ S.L) : False := by
  obtain ⟨a, b, hab, hac, had, hbc, hbd, hall⟩ := fin4_others c d hcd
  have honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = a ∨ j = b := by
    intro j s hs hj
    rcases hall j with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hj (hc s hs).1
    · exact absurd hj (hd s hs).1

  have hlate : ∀ A B : Fin 4, (∀ j s, t₀ ≤ s → S.pos j s = 0 → j = A ∨ j = B) →
      ∀ t, ∃ s, t ≤ s ∧ S.pos A s = 0 := by
    intro A B hAB t
    by_contra hno
    push Not at hno
    refine lemmaA_four S h hL (max t t₀) (le_max_of_le_right ht₀) B ?_
    intro j s hs hjs
    rcases hAB j s (le_trans (le_max_right _ _) hs) hjs with rfl | rfl
    · exact absurd hjs (hno s (le_trans (le_max_left _ _) hs))
    · rfl
  have huniv : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall j
  have hsum : S.v a + S.v b < ∑ i, S.v i := by
    have hc0 := hv c
    have hd0 := hv d
    rw [huniv, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    linarith
  have honly' : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = b ∨ j = a := fun j s hs hj => (honly j s hs hj).symm
  have hfin : ∀ j s, j ≠ a → j ≠ b → t₀ ≤ s → S.pos j s = S.L → False := by
    intro j s hja hjb hs hjL
    rcases hall j with rfl | rfl | rfl | rfl
    · exact hja rfl
    · exact hjb rfl
    · exact (hc s hs).2 hjL
    · exact (hd s hs).2 hjL
  rcases le_total (S.v b) (S.v a) with hle | hle
  · obtain ⟨j, s, hja, hjb, hs, hjL⟩ := pair_at_end0 S h a b hab (hv a) (hv b) hle (by linarith) t₀ ht₀ honly
      (hlate a b honly) (hlate b a honly')
    exact hfin j s hja hjb hs hjL
  · obtain ⟨j, s, hjb, hja, hs, hjL⟩ := pair_at_end0 S h b a hab.symm (hv b) (hv a) hle (by linarith) t₀ ht₀ honly'
      (hlate b a honly') (hlate a b honly)
    exact hfin j s hja hjb hs hjL

theorem twoAtEnd0_four (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) : TwoAtEnd0 S := by
  intro t₀ i
  by_contra hno
  push Not at hno
  exact lemmaA_four S h hL (max t₀ 0) (le_max_right _ _) i
    (fun j s hs hjs => hno j s (le_trans (le_max_left _ _) hs) hjs)

theorem two_off_ends_all (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L)
    (c d : Fin 4) (hcd : c ≠ d) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (hc : ∀ s, t₀ ≤ s → S.pos c s ≠ 0 ∧ S.pos c s ≠ S.L)
    (hd : ∀ s, t₀ ≤ s → S.pos d s ≠ 0 ∧ S.pos d s ≠ S.L) : False := by
  set δ := (S.L - (∑ i, S.v i) / 2) / 4 with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by norm_num)
  have hsum : ∑ i, (S.bump δ hδ0.le).v i = ∑ i, S.v i + 4 * δ := by
    show ∑ i : Fin 4, (S.v i + δ) = _
    rw [Finset.sum_add_distrib]
    simp
  refine two_off_ends (S.bump δ hδ0.le) h (fun i => by show 0 < S.v i + δ; linarith [S.v_nonneg i]) ?_
    c d hcd t₀ ht₀ hc hd
  rw [hsum]
  show (∑ i, S.v i + 4 * δ) / 2 < S.L
  have h4 : 4 * δ = S.L - (∑ i, S.v i) / 2 := by rw [hδ]; ring
  linarith

theorem offEnds_two (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L)
    (c d : Fin 4) (hcd : c ≠ d) (hc : OffEnds S c) (hd : OffEnds S d) : False := by
  obtain ⟨⟨Nc0, hc0⟩, ⟨NcL, hcL⟩⟩ := hc
  obtain ⟨⟨Nd0, hd0⟩, ⟨NdL, hdL⟩⟩ := hd
  refine two_off_ends_all S h hL c d hcd (max (max (max Nc0 NcL) (max Nd0 NdL)) 0) (le_max_right _ _) ?_ ?_
  · intro s hs
    have h1 : Nc0 ≤ s := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    have h2 : NcL ≤ s := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hs
    refine ⟨hc0 s h1, fun heq => hcL s h2 ?_⟩
    show S.L - S.pos c s = 0
    rw [heq, sub_self]
  · intro s hs
    have h1 : Nd0 ≤ s := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hs
    have h2 : NdL ≤ s := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hs
    refine ⟨hd0 s h1, fun heq => hdL s h2 ?_⟩
    show S.L - S.pos d s = 0
    rw [heq, sub_self]

end Patrolling
