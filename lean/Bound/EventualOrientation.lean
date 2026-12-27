import Mathlib

namespace Patrolling

open Set

private theorem no_later_other {A B : Set ℝ} (hB : IsClosed B) {N s r : ℝ} (hs : s ∈ A) (hr : r ∈ B)
    (hNs : N ≤ s) (hsr : s ≤ r)
    (hcover : ∀ T : ℝ, N+1 ≤ T → ∃ t ∈ Ico (T-1) T, t ∈ A ∨ t ∈ B)
    (hsep : ∀ u ∈ A, ∀ v ∈ B, N ≤ u → N ≤ v → 1 < |u-v|) : False := by
  let C := Icc s r ∩ B
  have hc : IsCompact C := isCompact_Icc.inter_right hB
  have hn : C.Nonempty := ⟨r, ⟨hsr, le_rfl⟩, hr⟩
  let b := sInf C
  have hb : b ∈ C := hc.sInf_mem hn
  have hNb := hNs.trans hb.1.1
  have gap := hsep s hs b hb.2 hNs hNb
  rw [abs_of_nonpos (sub_nonpos.mpr hb.1.1)] at gap
  obtain ⟨u,hu,ha | hbu⟩ := hcover b (by linarith)
  · have hd := hsep u ha b hb.2 (by linarith [hu.1]) hNb
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2.le)] at hd
    linarith [hu.1]
  · have huC : u ∈ C := ⟨⟨by linarith [hu.1], hu.2.le.trans hb.1.2⟩,hbu⟩
    exact (not_le_of_gt hu.2) (csInf_le hc.bddBelow huC)

theorem eventual_orientation {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) (N : ℝ)
    (hcover : ∀ T : ℝ, N+1 ≤ T → ∃ t ∈ Ico (T-1) T, t ∈ A ∨ t ∈ B)
    (hsep : ∀ s ∈ A, ∀ t ∈ B, N ≤ s → N ≤ t → 1 < |s-t|) :
    (∀ t, N ≤ t → t ∉ A) ∨ ∀ t, N ≤ t → t ∉ B := by
  by_contra! hno
  obtain ⟨⟨s,hNs,ha⟩,r,hNr,hb⟩ := hno
  rcases le_total s r with hsr | hrs
  · exact no_later_other hB ha hb hNs hsr hcover hsep
  · apply no_later_other hA hb ha hNr hrs
    · intro T hT
      obtain ⟨t,ht,hit⟩ := hcover T hT
      exact ⟨t,ht,hit.symm⟩
    · intro u hu v hv hNu hNv
      simpa only [abs_sub_comm u v] using hsep v hv u hu hNv hNu

end Patrolling
