import Bound.SharedGuardDuration
import Bound.Confined

namespace Patrolling

open Set

theorem off_partner_reach (S : Schedule 4) (h : Patrols S) (f m l r : Fin 4)
    (all : ∀ i, i=f ∨ i=m ∨ i=l ∨ i=r) (ne : f≠m)
    (total : ∑ i,S.v i=S.v f+S.v m+S.v l+S.v r)
    (order : S.v f ≤ S.v m) (gain : (∑ i,S.v i)/2<S.L)
    (shortL : S.v l<S.L) (shortR : S.v r<S.L)
    (N : ℝ) (nn : 0 ≤ N) (off : ∀ t, N ≤ t → S.pos m t≠0 ∧ S.pos m t≠S.L)
    (t : ℝ) (late : N+3 ≤ t) :
    min (S.pos f t) (S.L-S.pos f t) ≤ (2-S.v f/(2*S.v m))*S.v f := by
  have pos := (S.v_nonneg f).lt_of_ne (fun eq => gain.not_ge (four_agents_of_zero_speed S h f eq.symm))
  let R := 2-S.v f/(2*S.v m)
  have rn : R ≤ 2 := sub_le_self _ (div_nonneg pos.le (by linarith))
  by_contra! beyond
  obtain ⟨u,ru,small⟩ := exists_between (lt_min (show R < 3 by linarith)
    ((lt_div_iff₀ pos).mpr beyond))
  obtain ⟨three,stop⟩ := lt_min_iff.mp small
  have far := (lt_div_iff₀ pos).mp stop
  have long : 4-S.v f/S.v m < (t+u)-(t-u) := by
    have eq : 2*(S.v f/(2*S.v m))=S.v f/S.v m := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    dsimp [R] at ru
    linarith
  obtain ⟨i,who,w,hw,hit⟩ := pair_endpoint_horizon S h f m l r all ne total order gain shortL shortR
    (t-u) (t+u) (by linarith) long
  rcases who with rfl|rfl
  · have near : |t-w| ≤ u := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    obtain ⟨lo,hi⟩ := abs_le.mp ((S.speed i t w).trans (mul_le_mul_of_nonneg_left near pos.le))
    obtain ⟨a,b⟩ := lt_min_iff.mp far
    rcases hit with z|z <;> linarith
  · have avoid := off w (by linarith [hw.1])
    exact hit.elim avoid.1 avoid.2

theorem off_partner_bound (S : Schedule 4) (h : Patrols S) (f m l r : Fin 4)
    (all : ∀ i, i=f ∨ i=m ∨ i=l ∨ i=r) (ne : f≠m)
    (total : ∑ i,S.v i=S.v f+S.v m+S.v l+S.v r)
    (order : S.v f ≤ S.v m) (gain : (∑ i,S.v i)/2<S.L)
    (shortL : S.v l<S.L) (shortR : S.v r<S.L)
    (N : ℝ) (nn : 0 ≤ N) (off : ∀ t, N ≤ t → S.pos m t≠0 ∧ S.pos m t≠S.L) :
    let X := (2-S.v f/(2*S.v m))*S.v f
    S.L ≤ max (2*X) (X+(S.v m+S.v l+S.v r)/2) := by
  intro X
  rcases le_or_gt S.L (2*X) with small|large
  · exact small.trans (le_max_left ..)
  have side (t) (late : N+3 ≤ t) :=
    off_partner_reach S h f m l r all ne total order gain shortL shortR N nn off t late
  have avoid (t) (late : N+3 ≤ t) (hit : S.pos f t=S.L/2) : False := by
    have low : min (S.pos f t) (S.L-S.pos f t) ≤ X := side t late
    rcases min_le_iff.mp low with lo|lo <;> linarith
  have xn : 0 ≤ X := le_trans (le_min (S.inside f (N+3)).1
    (sub_nonneg.mpr (S.inside f (N+3)).2)) (side _ le_rfl)
  have sum : (∑ j : Fin 3, S.v (f.succAbove j))=S.v m+S.v l+S.v r := by
    rw [Fin.sum_univ_succAbove S.v f] at total
    linarith
  apply le_trans _ (le_max_right ..)
  rw [←sum]
  rcases lt_or_gt_of_ne (avoid (N+3) le_rfl) with low|high
  · have keep (t) (ht : N+3 ≤ t) : S.pos f t ∈ Icc 0 X := by
      refine ⟨(S.inside f t).1,?_⟩
      rcases min_le_iff.mp (side t ht) with ok|other
      · exact ok
      change S.L-S.pos f t ≤ X at other
      obtain ⟨w,hw,hit⟩ := intermediate_value_Icc ht (S.continuous_pos f).continuousOn
        (show S.L/2 ∈ Icc (S.pos f (N+3)) (S.pos f t) from ⟨low.le,by linarith⟩)
      exact (avoid w hw.1 hit).elim
    simpa only [sub_zero] using four_agents_confined S h f le_rfl xn (by linarith) (by linarith) keep
  have keep (t) (ht : N+3 ≤ t) : S.pos f t ∈ Icc (S.L-X) S.L := by
    refine ⟨?_,(S.inside f t).2⟩
    rcases min_le_iff.mp (side t ht) with other|ok
    · change S.pos f t ≤ X at other
      obtain ⟨w,hw,hit⟩ := intermediate_value_Icc' ht (S.continuous_pos f).continuousOn
        (show S.L/2 ∈ Icc (S.pos f t) (S.pos f (N+3)) from ⟨by linarith,high.le⟩)
      exact (avoid w hw.1 hit).elim
    change S.L-S.pos f t ≤ X at ok
    linarith
  simpa only [sub_sub_cancel] using four_agents_confined S h f (by linarith)
    (by linarith) le_rfl (by linarith) keep

end Patrolling
