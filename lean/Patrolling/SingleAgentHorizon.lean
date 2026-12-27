import Mathlib

namespace Patrolling
open Set

theorem one_agent_finite_span_closed (p : ℝ → ℝ) (V : ℝ) (hV : 0 ≤ V) (lip : ∀ s t, |p t-p s| ≤ V*|t-s|) (a b x y : ℝ)
    (hlen : 1 ≤ b-a) (hwide : V/2 < y-x)
    (serve : ∀ T ∈ Icc (a+1) b,
      (∃ t ∈ Icc (T-1) T, p t=x) ∧ (∃ t ∈ Icc (T-1) T, p t=y)) : y-x ≤ V*(2-(b-a)) := by
  have front := serve (a+1) ⟨le_rfl,by linarith⟩
  have back := serve b ⟨by linarith,le_rfl⟩
  obtain ⟨u,hu,pu⟩ := front.1
  obtain ⟨v,hv,pv⟩ := front.2
  have ordered {u v w X Y : ℝ} (hu : u ∈ Icc (a+1-1) (a+1)) (hv : v ∈ Icc (a+1-1) (a+1))
      (hw : w ∈ Icc (b-1) b) (huv : u ≤ v) (pu : p u=X) (pv : p v=Y) (pw : p w=X)
      (dist : |Y-X| = y-x) (coverX : ∀ T ∈ Icc (a+1) b, ∃ t ∈ Icc (T-1) T, p t=X) :
      y-x ≤ V*(2-(b-a)) := by
    have H := lip u v
    rw [pu,pv,dist,abs_of_nonneg (sub_nonneg.mpr huv)] at H
    have K := lip w v
    rw [pw,pv,dist] at K
    rcases le_or_gt w v with hwv | hvw
    · rw [abs_of_nonneg (sub_nonneg.mpr hwv)] at K
      exact K.trans (mul_le_mul_of_nonneg_left (by linarith [hw.1,hv.2]) hV)
    · rw [abs_of_nonpos (by linarith : v-w ≤ 0)] at K
      have du : 1/2 < v-u := by
        by_contra! h
        have C := mul_le_mul_of_nonneg_left h hV
        nlinarith only [C,H,hwide]
      have dw : 1/2 < w-v := by
        by_contra! h
        have C := mul_le_mul_of_nonneg_left h hV
        nlinarith only [C,K,hwide]
      obtain ⟨z,hz,hzX⟩ := coverX (v+1/2) ⟨by linarith [hu.1], by linarith [hw.2]⟩
      have J := lip z v
      rw [hzX,pv,dist] at J
      have near : |v-z| ≤ 1/2 := abs_le.2 ⟨by linarith [hz.2],by linarith [hz.1]⟩
      have C := mul_le_mul_of_nonneg_left near hV
      nlinarith only [J,C,hwide]
  have width_pos : 0 ≤ y-x := by linarith
  rcases le_total u v with h | h
  · obtain ⟨w,hw,pw⟩ := back.1
    exact ordered hu hv hw h pu pv pw (abs_of_nonneg width_pos) (fun T hT => (serve T hT).1)
  · obtain ⟨w,hw,pw⟩ := back.2
    exact ordered hv hu hw h pv pu pw (by rw [abs_sub_comm,abs_of_nonneg width_pos]) (fun T hT => (serve T hT).2)

end Patrolling
