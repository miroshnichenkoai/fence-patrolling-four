import Bound.OrderedPairs.PathCase

namespace Patrolling

open Set OrderedPairs

def PrivateEnd (S : Schedule 4) (a b : Fin 4) (N R : ℝ) : Prop :=
  ∀ i t, N ≤ t → S.pos i t < R → i=a ∨ i=b

private theorem private_home (S : Schedule 4) (h : Patrols S) (a b : Fin 4) (N R : ℝ)
    (rp : 0 < R) (own : PrivateEnd S a b N R) (t : ℝ) (tn : 0 ≤ t) (late : N ≤ t) :
    ∃ u∈Icc t (t+1), S.pos a u=0 ∨ S.pos b u=0 := by
  obtain ⟨i,u,hu,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg a⟩ (t+1) (by linarith)
  refine ⟨u,⟨by linarith [hu.1],hu.2.le⟩,?_⟩
  rcases own i u (by linarith [hu.1]) (by linarith) with rfl | rfl
  · exact Or.inl hit
  · exact Or.inr hit

private theorem private_gap (S : Schedule 4) (h : Patrols S) (a b : Fin 4) (N R t : ℝ)
    (own : PrivateEnd S a b N R) (ra : S.v a/2 < R) (rb : S.v b/2 < R)
    (nn : 0 ≤ N) (late : N+1 ≤ t) (y : ℝ)
    (low : ∀ u∈Icc t (t+1), S.pos a u < y) (high : ∀ u∈Icc t (t+1), y < S.pos b u) : False := by
  have ht : t∈Icc t (t+1) := ⟨le_rfl,by linarith⟩
  have fill (x : ℝ) (xn : 0 ≤ x) (xr : x < R) (xy : x ≤ y) :
      ∃ u∈Icc t (t+1), S.pos a u=x := by
    obtain ⟨i,u,hu,hit⟩ := h x ⟨xn,by linarith [high t ht,(S.inside b t).2]⟩ (t+1) (by linarith)
    have win : u∈Icc t (t+1) := ⟨by linarith [hu.1],hu.2.le⟩
    rcases own i u (by linarith [win.1]) (by linarith) with eq | eq
    · exact ⟨u,win,eq ▸ hit⟩
    · rw [eq] at hit; linarith [high u win]
  have ry : R ≤ y := by
    by_contra! less
    obtain ⟨u,hu,hit⟩ := fill y (by linarith [low t ht,(S.inside a t).1]) less le_rfl
    linarith [low u hu]
  obtain ⟨x,ax,xr⟩ := exists_between ra
  obtain ⟨u,hu,hit⟩ := fill x (by linarith [S.v_nonneg a]) xr (xr.le.trans ry)
  obtain ⟨w,hw,zero⟩ := private_home S h a b N R (by linarith [S.v_nonneg a]) own (u-1/2)
    (by linarith [hu.1]) (by linarith [hu.1])
  have dt : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
  have move (i) := (le_abs_self _).trans ((S.speed i u w).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg i)))
  rcases zero with z | z
  · linarith [move a]
  · linarith [move b,high u hu]

theorem private_end_window (S : Schedule 4) (h : Patrols S) (a b : Fin 4) (N R t : ℝ)
    (own : PrivateEnd S a b N R) (ra : S.v a/2 < R) (rb : S.v b/2 < R)
    (nn : 0 ≤ N) (late : N+1 ≤ t) :
    (∃ u∈Icc t (t+1), S.pos a u=0 ∨ S.pos b u=0) ∧
    ∃ u∈Icc t (t+1), ∃ w∈Icc t (t+1), S.pos a u=S.pos b w := by
  refine ⟨private_home S h a b N R (by linarith [S.v_nonneg a]) own t (by linarith) (by linarith),?_⟩
  by_contra! no
  rcases separated_of_no_meet (S.continuous_pos a) (S.continuous_pos b) (by linarith : t ≤ t+1) no with
    ⟨y,low,high⟩ | ⟨y,low,high⟩
  · exact private_gap S h a b N R t own ra rb nn late y low high
  · exact private_gap S h b a N R t (fun i s hs z => (own i s hs z).symm) rb ra nn late y low high

theorem private_ends_partition (S : Schedule 4) (h : Patrols S) (a b c d : Fin 4)
    (hall : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=d) (N R T : ℝ) (nn : 0 ≤ N)
    (left : PrivateEnd S a b N R) (right : PrivateEnd S.reflect c d N T)
    (ra : S.v a/2 < R) (rb : S.v b/2 < R) (tc : S.v c/2 < T) (td : S.v d/2 < T) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! gain
  obtain ⟨t,late,bad⟩ := pair_split_fails_late S h gain a b c d hall (N+1)
  obtain ⟨⟨x,hx,z⟩,u,hu,v,hv,eq⟩ := private_end_window S h a b N R t left ra rb nn late
  obtain ⟨⟨y,hy,e⟩,r,hr,s,hs,same⟩ := private_end_window S.reflect h.reflect c d N T t right tc td nn late
  change S.L-S.pos c y=0 ∨ S.L-S.pos d y=0 at e
  change S.L-S.pos c r=S.L-S.pos d s at same
  rcases bad with miss | apart | miss | apart
  · exact z.elim (miss x hx).1 (miss x hx).2
  · exact apart u hu v hv eq
  · rcases e with l | l
    · exact (miss y hy).1 (by linarith)
    · exact (miss y hy).2 (by linarith)
  · exact apart r hr s hs (by linarith)

end Patrolling
