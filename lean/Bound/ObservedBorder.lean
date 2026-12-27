import Bound.AtlasEdges

namespace Patrolling

theorem observed_window_border {k : ℕ} [NeZero k] (S : Schedule k) (h : Patrols S)
    (W : ℝ) (cap : ∀ i, S.v i ≤ W) (A : Finset (Fin k)) (r X : ℝ) (hx : 0 ≤ X)
    (late : 1+(Aᶜ.card:ℝ)/2 ≤ r+1/2) (observed : ∀ i ∈ A, S.wmax i (r+1/2) ≤ X) :
    S.L ≤ X+∑ i ∈ Aᶜ, S.v i*W/(S.v i+W) := by
  refine le_of_forall_pos_le_add (fun ε pos => ?_)
  let η := ε/((Aᶜ.card:ℝ)+1)
  have he : 0<η := by dsimp [η]; positivity
  have B := border_chain S h (S.L_nonneg 0) W cap η he Aᶜ.card A (r+1/2) X rfl hx observed late
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at B
  have eq : η*((Aᶜ.card:ℝ)+1)=ε := div_mul_cancel₀ _ (by positivity)
  nlinarith only [B,eq,he]

end Patrolling
