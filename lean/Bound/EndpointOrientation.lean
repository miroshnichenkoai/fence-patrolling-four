import Bound.EventualOrientation
import Bound.Points

namespace Patrolling

open Set

theorem endpoint_orientation {k : ℕ} (S : Schedule k) (h : Patrols S) (a b c : Fin k)
    (N : ℝ) (hN : 0 ≤ N) (hspeed : ∀ i, S.v i < S.L)
    (owners : ∀ i t, N ≤ t → (S.pos i t=0 ∨ S.pos i t=S.L) → i=a ∨ i=b ∨ i=c)
    (separate : ∀ s t, N ≤ s → N ≤ t → |s-t| ≤ 1 →
      ¬ ((S.pos a s=0 ∧ S.pos b t=0) ∨ (S.pos a s=S.L ∧ S.pos b t=S.L))) :
    ((∀ i t, N ≤ t → S.pos i t=0 → i=a ∨ i=c) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=b ∨ i=c)) ∨
    ((∀ i t, N ≤ t → S.pos i t=0 → i=b ∨ i=c) ∧ (∀ i t, N ≤ t → S.pos i t=S.L → i=a ∨ i=c)) := by
  let A : Set ℝ := {t | S.pos a t=0} ∪ {t | S.pos b t=S.L}
  let B : Set ℝ := {t | S.pos b t=0} ∪ {t | S.pos a t=S.L}
  have dis (i : Fin k) (s t : ℝ) (h0 : S.pos i s=0) (hL : S.pos i t=S.L) (hd : |s-t| ≤ 1) : False := by
    have H := (S.speed i s t).trans (mul_le_mul_of_nonneg_left hd (S.v_nonneg i))
    rw [h0,hL,zero_sub,abs_neg,abs_of_nonneg (S.L_nonneg i),mul_one] at H
    exact (not_le_of_gt (hspeed i)) H
  have cover (T : ℝ) (ht : N+1≤T) : ∃ t ∈ Ico (T-1) T, t∈A ∨ t∈B := by
    obtain ⟨i,s,hs,hi⟩ := h 0 ⟨le_rfl,S.L_nonneg a⟩ T (by linarith)
    obtain ⟨j,t,hu,hj⟩ := h S.L ⟨S.L_nonneg a,le_rfl⟩ T (by linarith)
    rcases owners i s (by linarith [hs.1]) (Or.inl hi) with rfl | rfl | rfl
    · exact ⟨s,hs,Or.inl (Or.inl hi)⟩
    · exact ⟨s,hs,Or.inr (Or.inl hi)⟩
    rcases owners j t (by linarith [hu.1]) (Or.inr hj) with rfl | rfl | rfl
    · exact ⟨t,hu,Or.inr (Or.inr hj)⟩
    · exact ⟨t,hu,Or.inl (Or.inr hj)⟩
    · exact (dis _ s t hi hj (abs_le.mpr ⟨by linarith [hs.1,hu.2],by linarith [hs.2,hu.1]⟩)).elim
  have apart (s : ℝ) (hs : s ∈ A) (t : ℝ) (ht : t ∈ B) (hns : N ≤ s) (hnt : N ≤ t) : 1 < |s-t| := by
    by_contra! hd
    have hd' : |t-s| ≤ 1 := by rwa [abs_sub_comm]
    rcases hs with ha | hb <;> rcases ht with h₁ | h₂
    · exact separate s t hns hnt hd (Or.inl ⟨ha,h₁⟩)
    · exact dis a s t ha h₂ hd
    · exact dis b t s h₁ hb hd'
    · exact separate t s hnt hns hd' (Or.inr ⟨h₂,hb⟩)
  rcases eventual_orientation ((S.isClosed_visits a 0).union (S.isClosed_visits b S.L))
    ((S.isClosed_visits b 0).union (S.isClosed_visits a S.L)) N cover apart with off | off
  · right
    constructor
    · intro i t hn hit
      rcases owners i t hn (Or.inl hit) with rfl | rfl | rfl
      · exact (off t hn (Or.inl hit)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro i t hn hit
      rcases owners i t hn (Or.inr hit) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (off t hn (Or.inr hit)).elim
      · exact Or.inr rfl
  · left
    constructor
    · intro i t hn hit
      rcases owners i t hn (Or.inl hit) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (off t hn (Or.inl hit)).elim
      · exact Or.inr rfl
    · intro i t hn hit
      rcases owners i t hn (Or.inr hit) with rfl | rfl | rfl
      · exact (off t hn (Or.inr hit)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl

end Patrolling
