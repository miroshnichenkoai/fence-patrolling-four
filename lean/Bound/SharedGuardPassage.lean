import Bound.PairedSpeedBounds

namespace Patrolling

open Set

theorem shared_at_zero (S : Schedule 4) (h : Patrols S) (f g : Fin 4) (N : ℝ)
    (gain : (∑ i,S.v i)/2<S.L)
    (owners : ∀ i w, N ≤ w → S.pos i w=0 → S.pos f w=0 ∨ S.pos g w=0) :
    0∈S.recurrentPositions f := by
  intro T
  by_contra! no
  let M := max 0 (max N T)
  apply lemmaA_of' three_agents_all S h gain M (le_max_left ..) g
  intro i t late hit
  exact (owners i t (((le_max_left N T).trans (le_max_right ..)).trans late) hit).resolve_left
    (no t (((le_max_right N T).trans (le_max_right ..)).trans late))

theorem clean_guard_passage (S : Schedule 4) (f : Fin 4) (u v : ℝ)
    (order : u ≤ v) (zero : S.pos f u=0) (full : S.pos f v=S.L) (pos : 0<S.L) :
    ∃ s t : ℝ, u ≤ s ∧ s<t ∧ t ≤ v ∧ S.pos f s=0 ∧ S.pos f t=S.L ∧
      ∀ w∈Ioo s t, S.pos f w ≠ 0 ∧ S.pos f w ≠ S.L := by
  obtain ⟨t,ht,far,first⟩ := S.first_visit f S.L u v ⟨v,⟨order,le_rfl⟩,full⟩
  obtain ⟨s,hs,near,last⟩ := S.last_visit f 0 u t ⟨u,⟨le_rfl,ht.1⟩,zero⟩
  refine ⟨s,t,hs.1,lt_of_le_of_ne hs.2 (by rintro rfl; linarith),ht.2,near,far,?_⟩
  intro w hw
  exact ⟨fun eq => hw.1.not_ge (last w ⟨hs.1.trans hw.1.le,hw.2.le⟩ eq),
    fun eq => hw.2.not_ge (first w ⟨hs.1.trans hw.1.le,hw.2.le.trans ht.2⟩ eq)⟩

private theorem keep_order_on_interval (S : Schedule 4) (l r : Fin 4) {s e : ℝ}
    (separate : ∀ z∈Ioo s e, S.pos l z≠S.pos r z) :
    (∀ z∈Ioo s e, S.pos l z<S.pos r z) ∨ (∀ z∈Ioo s e, S.pos r z<S.pos l z) := by
  by_cases left : ∀ z∈Ioo s e, S.pos l z<S.pos r z
  · exact Or.inl left
  right
  push Not at left
  obtain ⟨u,hu,rev⟩ := left
  intro t ht
  by_contra! before
  have meet (i j : Fin 4) (x y : ℝ) (hx : x∈Ioo s e) (hy : y∈Ioo s e) (xy : x ≤ y)
      (lo : S.pos i x ≤ S.pos j x) (hi : S.pos j y ≤ S.pos i y) :
      ∃ z∈Ioo s e, S.pos i z=S.pos j z := by
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc xy ((S.continuous_pos i).sub (S.continuous_pos j)).continuousOn
      (show 0∈Icc (S.pos i x-S.pos j x) (S.pos i y-S.pos j y) from ⟨by linarith,by linarith⟩)
    exact ⟨z,⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩,sub_eq_zero.mp eq⟩
  rcases le_total t u with tu | ut
  · obtain ⟨z,hz,eq⟩ := meet l r t u ht hu tu before rev
    exact separate z hz eq
  · obtain ⟨z,hz,eq⟩ := meet r l u t hu ht ut rev before
    exact separate z hz eq.symm

theorem only_two_guard_pins (S : Schedule 4) (h : Patrols S) (l r : Fin 4)
    (shortL : S.v l<S.L) (shortR : S.v r<S.L)
    (s t : ℝ) (start : 0 ≤ s)
    (choices : ∀ i w, w∈Ioo s t → S.pos i w=0 ∨ S.pos i w=S.L → i=l ∨ i=r) :
    (∀ y ∈ Ioo (s+1/2) (t-1/2), S.pos l y ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r y) ∨
    (∀ y ∈ Ioo (s+1/2) (t-1/2), S.pos r y ≤ S.v r/2 ∧ S.L-S.v l/2 ≤ S.pos l y) := by
  let J := Ioo (s+1/2) (t-1/2)
  have both (y : ℝ) (hy : y∈J) :
      (S.pos l y ≤ S.v l/2 ∧ S.L-S.v r/2 ≤ S.pos r y) ∨
      (S.pos r y ≤ S.v r/2 ∧ S.L-S.v l/2 ≤ S.pos l y) := by
    change y∈Ioo (s+1/2) (t-1/2) at hy
    obtain ⟨i,p,hp,hz⟩ := h 0 ⟨le_rfl,S.L_nonneg l⟩ (y+1/2) (by linarith [hy.1])
    obtain ⟨j,q,hq,hl⟩ := h S.L ⟨S.L_nonneg l,le_rfl⟩ (y+1/2) (by linarith [hy.1])
    have band (w : ℝ) (hw : w∈Ico (y+1/2-1) (y+1/2)) : w∈Ioo s t :=
      ⟨by linarith [hw.1,hy.1],by linarith [hw.2,hy.2]⟩
    have ci := choices i p (band p hp) (Or.inl hz)
    have cj := choices j q (band q hq) (Or.inr hl)
    have ne : i≠j := by
      rintro rfl
      have move := (S.speed i q p).trans (mul_le_mul_of_nonneg_left
        (show |q-p|≤1 from abs_le.mpr ⟨by linarith [hp.2,hq.1],by linarith [hp.1,hq.2]⟩) (S.v_nonneg i))
      rw [hl,hz,sub_zero,abs_of_nonneg (S.L_nonneg i)] at move
      rcases ci with rfl | rfl <;> linarith
    have close (k : Fin 4) (w : ℝ) (hw : w∈Ico (y+1/2-1) (y+1/2)) :
        |S.pos k y-S.pos k w|≤S.v k/2 := by
      have move := (S.speed k y w).trans (mul_le_mul_of_nonneg_left
        (show |y-w|≤1/2 from abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩) (S.v_nonneg k))
      linarith only [move]
    have first := close i p hp
    have last := close j q hq
    rw [hz,sub_zero,abs_of_nonneg (S.inside i y).1] at first
    rw [hl] at last
    have final : S.L-S.v j/2 ≤ S.pos j y := by linarith [(abs_le.mp last).1]
    rcases ci with rfl | rfl <;> rcases cj with rfl | rfl <;> tauto
  have width : (S.v l+S.v r)/2<S.L := by linarith
  have sep (z : ℝ) (hz : z∈J) : S.pos l z≠S.pos r z := by
    intro eq
    rcases both z hz with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> linarith
  rcases keep_order_on_interval S l r sep with forward | backward
  · exact Or.inl (fun w hw => (both w hw).resolve_right (fun opp => by linarith [forward w hw,opp.1,opp.2]))
  · exact Or.inr (fun w hw => (both w hw).resolve_left (fun opp => by linarith [backward w hw,opp.1,opp.2]))

end Patrolling
