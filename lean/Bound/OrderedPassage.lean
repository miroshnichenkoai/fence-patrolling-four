import Bound.RangeBound
import Bound.EndpointSpeedClass
import Bound.Compactness
import Bound.Confined
import Bound.Points
import Bound.EndpointKeepers

namespace Patrolling

open Set

theorem length_le_return_time {k : ℕ} (S : Schedule k) (f : Fin k) (W : ℝ)
    (zero : 0 ∈ S.recurrentPositions f) (full : S.L ∈ S.recurrentPositions f)
    (returns : ∃ N : ℝ, ∀ s, N ≤ s → ∃ t ∈ Ico s (s+W), S.pos f t=0 ∨ S.pos f t=S.L) :
    S.L ≤ W * S.v f := by
  obtain ⟨N,tail⟩ := returns
  obtain ⟨s₀,hs₀,z₀⟩ := zero N
  obtain ⟨t₀,ht₀,e₀⟩ := full s₀
  obtain ⟨t,ht,et,first⟩ := S.first_visit f S.L s₀ t₀ ⟨t₀,⟨ht₀,le_rfl⟩,e₀⟩
  obtain ⟨s,hs,zs,last⟩ := S.last_visit f 0 s₀ t ⟨s₀,⟨le_rfl,ht.1⟩,z₀⟩
  have gap : t-s ≤ W := by
    by_contra! hg
    let a := (s+t-W)/2
    have sa : s < a := by dsimp [a]; linarith
    have at' : a+W < t := by dsimp [a]; linarith
    obtain ⟨q,hq,h₀|hL⟩ := tail a ((hs₀.trans hs.1).trans sa.le)
    · have hlast := last q ⟨(hs.1.trans sa.le).trans hq.1,hq.2.le.trans at'.le⟩ h₀
      linarith [hq.1]
    · have hfirst := first q ⟨(hs.1.trans sa.le).trans hq.1,(hq.2.le.trans at'.le).trans ht.2⟩ hL
      linarith [hq.2]
  have sp := S.speed f t s
  rw [et,zs,sub_zero,abs_of_nonneg (S.L_nonneg f),abs_of_nonneg (sub_nonneg.mpr hs.2)] at sp
  linarith [mul_le_mul_of_nonneg_left gap (S.v_nonneg f)]

end Patrolling
