import Bound.EndpointSpeedClass
import Bound.Border
import Bound.OrderedPairs.Bridge

namespace Patrolling

open OrderedPairs

theorem OrderedPairs.separated_of_no_meet {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {s e : ℝ}
    (hse : s ≤ e) (hno : ∀ u ∈ Set.Icc s e, ∀ w ∈ Set.Icc s e, f u ≠ g w) :
    (∃ y, (∀ u ∈ Set.Icc s e, f u < y) ∧ ∀ w ∈ Set.Icc s e, y < g w) ∨
      ∃ y, (∀ u ∈ Set.Icc s e, g u < y) ∧ ∀ w ∈ Set.Icc s e, y < f w := by
  have hne : (Set.Icc s e).Nonempty := Set.nonempty_Icc.2 hse
  obtain ⟨um, hum, hfm⟩ := isCompact_Icc.exists_isMinOn hne hf.continuousOn
  obtain ⟨uM, huM, hfM⟩ := isCompact_Icc.exists_isMaxOn hne hf.continuousOn
  obtain ⟨wm, hwm, hgm⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  obtain ⟨wM, hwM, hgM⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  rw [isMinOn_iff] at hfm hgm
  rw [isMaxOn_iff] at hfM hgM
  rcases lt_or_ge (f uM) (g wm) with h1 | h1
  · left
    refine ⟨(f uM + g wm) / 2, fun u hu => ?_, fun w hw => ?_⟩
    · linarith [hfM u hu]
    · linarith [hgm w hw]
  rcases lt_or_ge (g wM) (f um) with h2 | h2
  · right
    refine ⟨(g wM + f um) / 2, fun u hu => ?_, fun w hw => ?_⟩
    · linarith [hgM u hu]
    · linarith [hfm w hw]
  exfalso

  have hz1 : max (f um) (g wm) ∈ Set.Icc (f um) (f uM) := ⟨le_max_left _ _, max_le (hfm uM huM) h1⟩
  have hz2 : max (f um) (g wm) ∈ Set.Icc (g wm) (g wM) := ⟨le_max_right _ _, max_le h2 (hgm wM hwM)⟩
  obtain ⟨u, hu, hfu⟩ := isPreconnected_Icc.intermediate_value hum huM hf.continuousOn hz1
  obtain ⟨w, hw, hgw⟩ := isPreconnected_Icc.intermediate_value hwm hwM hg.continuousOn hz2
  exact hno u hu w hw (hfu.trans hgw.symm)

end Patrolling
