import Bound.EndpointSpeedClass
import Bound.OrderedPairs.Bridge

namespace Patrolling

open OrderedPairs

theorem OrderedPairs.sum_four (v : Fin 4 → ℝ) (a b c d : Fin 4) (hall : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) :
    ∑ i, v i = v a + v b + v c + v d := by
  have hs : Function.Surjective ![a, b, c, d] := by
    intro i
    rcases hall i with e | e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨2, by simp [e]⟩
    · exact ⟨3, by simp [e]⟩
  have hb : Function.Bijective ![a, b, c, d] := ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  rw [← hb.sum_comp v, Fin.sum_univ_four]
  simp

end Patrolling
