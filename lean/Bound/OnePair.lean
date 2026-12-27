import Bound.OneOdd

namespace Patrolling

theorem root_to_set {k : ℕ} (S : Schedule k) (h : Patrols S) (a : Fin k) (B : Fin k → Prop)
    (haB : ¬ B a) (t : ℝ) (ht : 0 ≤ t) (hat : S.pos a t = 0)
    (hvisit : ∃ b s, B b ∧ t ≤ s ∧ S.pos b s = 0)
    (hcover : ∀ i u, t ≤ u → S.pos i u = 0 → S.pos a u = 0 ∨ ∃ b, B b ∧ S.pos b u = 0) :
    ∃ b, B b ∧ RootAt S a b t := by
  obtain ⟨b₀, s₀, hb₀, hs₀, hbs⟩ := hvisit
  set V : Set ℝ := Set.Icc t s₀ ∩ ⋃ b : Fin k, {u | B b ∧ S.pos b u = 0} with hV
  have hclosed : IsClosed V := by
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun b => ?_)
    by_cases hb : B b
    · simpa [hb] using S.isClosed_visits b 0
    · simp [hb]
  have hne : V.Nonempty := ⟨s₀, ⟨hs₀, le_rfl⟩, Set.mem_iUnion.2 ⟨b₀, hb₀, hbs⟩⟩
  have hbounded : BddBelow V := ⟨t, fun u hu => hu.1.1⟩
  set tb := sInf V with htb
  have hfirst : tb ∈ V := hclosed.csInf_mem hne hbounded
  obtain ⟨b, hb, hbtb⟩ := Set.mem_iUnion.1 hfirst.2
  obtain ⟨ta, hta, hata, hlast⟩ := S.last_visit a 0 t tb ⟨t, ⟨le_rfl, hfirst.1.1⟩, hat⟩
  have hquiet : ∀ i u, ta < u → u < tb → S.pos i u ≠ 0 := by
    intro i u hau hub hi
    have htu := hta.1.trans hau.le
    rcases hcover i u htu hi with ha | ⟨j, hj, hju⟩
    · exact (not_le_of_gt hau) (hlast u ⟨htu, hub.le⟩ ha)
    · have hmem : u ∈ V := ⟨⟨htu, hub.le.trans hfirst.1.2⟩, Set.mem_iUnion.2 ⟨j, hj, hju⟩⟩
      exact (not_le_of_gt hub) (csInf_le hbounded hmem)
  refine ⟨b, hb, fun heq => haB (heq ▸ hb), ta, tb, hta.1, hta.2, ?_, hata, hbtb, hquiet⟩
  by_contra hgap
  push Not at hgap
  obtain ⟨i, u, hu, hi⟩ := h 0 ⟨le_rfl, S.L_nonneg a⟩ tb (by linarith [hta.1])
  exact hquiet i u (by linarith [hu.1]) hu.2 hi

theorem ordered_left_cases (S : Schedule 4) (hord : ∀ t, S.pos 0 t ≤ S.pos 1 t) {i : Fin 4} {t : ℝ}
    (hi : S.pos i t = 0) : S.pos 0 t = 0 ∨ S.pos 2 t = 0 ∨ S.pos 3 t = 0 := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact Or.inl hi
  · exact Or.inl (le_antisymm ((hord t).trans hi.le) (S.inside 0 t).1)
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem ordered_right_cases (S : Schedule 4) (hord : ∀ t, S.pos 0 t ≤ S.pos 1 t) {i : Fin 4} {t : ℝ}
    (hi : S.pos i t = S.L) : S.pos 1 t = S.L ∨ S.pos 2 t = S.L ∨ S.pos 3 t = S.L := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · exact Or.inl (le_antisymm (S.inside 1 t).2 (hi.ge.trans (hord t)))
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

end Patrolling
