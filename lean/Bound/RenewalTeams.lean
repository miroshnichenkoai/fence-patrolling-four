import Bound.EndTrap
import Bound.RenewalArithmetic
import Bound.SharedGuardPassage

namespace Patrolling

open Set

theorem crossing_team_limit (S : Schedule 4) (h : Patrols S)
    (a b c d N : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (cp : 0 < c) (nn : 0 ≤ N) (long : c < S.L)
    (left : ∀ i t,N ≤ t → S.pos i t=0 → i=1 ∨ i=2)
    (zero : 0∈S.recurrentPositions 2) (full : S.L∈S.recurrentPositions 2) :
    S.L ≤ max (stripEntryCost c a+d/2) (stripEntryCost c d+atlasHarmonic a d) := by
  by_contra! extra
  obtain ⟨low,high⟩ := max_lt_iff.mp extra
  obtain ⟨e,ep,small⟩ := exists_between (lt_min (show 0 < S.L-c by linarith)
    (lt_min (show 0 < S.L-stripEntryCost c a-d/2 by linarith)
      (show 0 < S.L-stripEntryCost c d-atlasHarmonic a d by linarith)))
  simp only [lt_min_iff] at small
  let x := c/2+e
  have room : x+c/2 < S.L := by dsimp [x]; linarith [small.1]
  have hx : x∈Icc 0 S.L := ⟨by dsimp [x]; linarith,by linarith⟩
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have slow : S.v 1 ≤ c ∧ S.v 2 ≤ c := by simp [v,bc]
  have joint (i u) (late : N+1 ≤ u) (team : i=1 ∨ i=2) (hit : S.pos i u=x) :
      S.pos 1 u ≤ x ∧ S.pos 2 u ≤ x := by
    obtain ⟨j,w,hw,z⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (u+1/2) (by linarith)
    have near : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have mv := (abs_le.mp ((S.speed j u w).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg j)))).2
    have other := left j w (by linarith [hw.1]) z
    dsimp [x] at hit ⊢
    rcases team with rfl | rfl <;> rcases other with rfl | rfl <;>
      constructor <;> linarith [slow.1,slow.2]
  obtain ⟨s,hs,z⟩ := zero (N+4)
  obtain ⟨t,ht,atL⟩ := full s
  obtain ⟨p,hp,start⟩ := intermediate_value_Icc ht (S.continuous_pos 2).continuousOn
    (show x∈Icc (S.pos 2 s) (S.pos 2 t) by rwa [z,atL])
  obtain ⟨w,hw,peak⟩ := full (p+1)
  obtain ⟨i,u,hu,atX⟩ := h x hx (w+1/2) (by linarith [hp.1])
  have outside : i=0 ∨ i=3 := by
    by_contra! no
    have test := joint i u (by linarith [hu.1,hp.1]) (by omega) atX
    have wu : |w-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have mv := (abs_le.mp ((S.speed 2 w u).trans (mul_le_mul_of_nonneg_left wu (S.v_nonneg 2)))).2
    linarith [test.2,slow.2]
  let V := Icc p u ∩ ({r | S.pos 0 r=x} ∪ {r | S.pos 3 r=x})
  have closed : IsClosed V := isClosed_Icc.inter ((S.isClosed_visits 0 x).union (S.isClosed_visits 3 x))
  have mem : u∈V := ⟨⟨by linarith [hu.1],le_rfl⟩,by
    rcases outside with rfl | rfl
    · exact Or.inl atX
    · exact Or.inr atX⟩
  let r := sInf V
  have below : BddBelow V := ⟨p,fun _ e => e.1.1⟩
  have first : r∈V := closed.csInf_mem ⟨u,mem⟩ below
  obtain ⟨q,hq,qr,both⟩ : ∃ q, p ≤ q ∧ |r-q| ≤ 1 ∧ S.pos 1 q ≤ x ∧ S.pos 2 q ≤ x := by
    rcases le_or_gt r (p+1) with close | far
    · exact ⟨p,le_rfl,abs_le.mpr ⟨by linarith [first.1.1],by linarith⟩,
        joint 2 p (by linarith [hp.1]) (Or.inr rfl) start⟩
    obtain ⟨j,q,hq,hit⟩ := h x hx r (by linarith [hp.1])
    have team : j=1 ∨ j=2 := by
      by_contra! no
      apply hq.2.not_ge
      apply csInf_le below
      refine ⟨⟨by linarith [hq.1],by linarith [hq.2,first.1.2]⟩,?_⟩
      rcases (show j=0 ∨ j=3 by omega) with rfl | rfl
      · exact Or.inl hit
      · exact Or.inr hit
    exact ⟨q,by linarith [hq.1],abs_le.mpr ⟨by linarith [hq.2],by linarith [hq.1]⟩,
      joint j q (by linarith [hp.1,hq.1]) team hit⟩
  have late : 3 ≤ q := by linarith [hp.1]
  rcases first.2 with eq | eq
  · have H := joint_strip_entry S h c d e cp ep cap 1 2 0 3 slow (by decide)
      r q late both qr (show S.pos 0 r=x from eq).le
    rw [show S.v 0=a by simp [v],show S.v 3=d by simp [v]] at H
    linarith [small.2.1,show atlasHarmonic d d ≤ d/2 from ratio_self d (cp.trans_le cd).le]
  · have H := joint_strip_entry S h c d e cp ep cap 1 2 3 0 slow (by decide)
      r q late both qr (show S.pos 3 r=x from eq).le
    rw [show S.v 0=a by simp [v],show S.v 3=d by simp [v]] at H
    linarith [small.2.2]

end Patrolling
