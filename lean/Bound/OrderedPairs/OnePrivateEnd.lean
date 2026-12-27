import Bound.OrderedPairs.PrivateEnds
import Bound.OrderedPairs.PathSlow
import Bound.ObservedBorder
import Bound.Confined
import Bound.SmallSpeedBound
import Bound.EqualFastGuards
import Bound.MetricBoard
import Bound.Partition
import Patrolling.Tools
import Bound.SingleAgentHorizon
import Bound.Border

namespace Patrolling

open OrderedPairs Set

theorem private_end_windows (S : Schedule 4) (h : Patrols S) (a b : Fin 4)
    (N R : ℝ) (nn : 0 ≤ N) (own : PrivateEnd S a b N R)
    (ab : S.v a ≤ S.v b) (room : S.v b/2 < R) :
    KeepEnd0 (S.shift (N+1)) a b ∧ RangesMeet (S.shift (N+1)) a b := by
  let T := S.shift (N+1)
  have both (u : ℝ) (un : 0 ≤ u) :
      (∃ x∈Icc u (u+1), T.pos a x=0 ∨ T.pos b x=0) ∧
      ∃ x∈Icc u (u+1), ∃ y∈Icc u (u+1), T.pos a x=T.pos b y := by
    obtain ⟨⟨z,hz,zero⟩,x,hx,y,hy,hit⟩ := private_end_window S h a b N R (u+(N+1)) own (by linarith)
      room nn (by linarith)
    have move (s) (hs : s∈Icc (u+(N+1)) (u+(N+1)+1)) : s-(N+1)∈Icc u (u+1) :=
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact ⟨⟨_,move _ hz,by simpa only [T,Schedule.shift,sub_add_cancel] using zero⟩,
      _,move _ hx,_,move _ hy,by simpa only [T,Schedule.shift,sub_add_cancel] using hit⟩
  exact ⟨fun u un => (both u un).1,fun u un => (both u un).2⟩

theorem private_end_reach (S : Schedule 4) (h : Patrols S) (a b : Fin 4)
    (N R : ℝ) (nn : 0 ≤ N) (own : PrivateEnd S a b N R)
    (ap : 0 < S.v a) (ab : S.v a ≤ S.v b) (room : S.v b/2 < R)
    (t : ℝ) (late : N+4 ≤ t) :
    S.pos a t ≤ (S.v a+S.v b)/2 ∧
    S.pos b t ≤ (S.v a+S.v b)/2+S.v a*(S.v b-S.v a)/(2*(S.v a+S.v b)) := by
  let T := S.shift (N+1)
  obtain ⟨home,meet⟩ := private_end_windows S h a b N R nn own ab room
  let X : Pair := ⟨S.v a,S.v b,T.pos a,T.pos b,ap,ab,T.speed a,T.speed b,
    fun u => (T.inside a u).1,fun u => (T.inside b u).1,home,meet⟩
  have peak := X.burst_le_b (s:=t-(N+1)) (by linarith)
  have slow := X.slow_le_share (s:=t-(N+1)) (by linarith)
  simpa only [X,T,Pair.c,Pair.b,Schedule.shift,sub_add_cancel] using And.intro slow peak

theorem one_private_end_partition (S : Schedule 4) (h : Patrols S) (a b c d : Fin 4)
    (all : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=d) (N R : ℝ) (nn : 0 ≤ N)
    (own : PrivateEnd S a b N R) (ab : S.v a ≤ S.v b) (room : S.v b/2 < R)
    (pay : S.v a*(S.v b-S.v a)/(S.v a+S.v b) ≤ min (S.v c) (S.v d)) :
    S.L ≤ (∑ i,S.v i)/2 := by
  by_contra! gain
  have ap : 0 < S.v a := by
    by_contra! no
    exact gain.not_ge (four_agents_of_zero_speed S h a (le_antisymm no (S.v_nonneg a)))
  let B := S.v a*(S.v b-S.v a)/(2*(S.v a+S.v b))
  have bn : 0 ≤ B := div_nonneg (mul_nonneg ap.le (sub_nonneg.mpr ab)) (by linarith)
  have half : 2*B ≤ min (S.v c) (S.v d) := by
    dsimp [B]; convert pay using 1; field_simp [show 0 < S.v a+S.v b by linarith] <;> ring
  let H := S.L-(S.v a+S.v b)/2-B
  have right : PrivateEnd S.reflect c d (N+4) H := by
    intro i t late near
    change S.L-S.pos i t < S.L-(S.v a+S.v b)/2-B at near
    obtain ⟨low,high⟩ := private_end_reach S h a b N R nn own ap ab room t late
    change S.pos b t ≤ (S.v a+S.v b)/2+B at high
    rcases all i with eq | eq | eq | eq <;> first | exact Or.inl eq | exact Or.inr eq | rw [eq] at near; linarith
  have sum := sum_four S.v a b c d all
  have left : PrivateEnd S a b (N+4) R := fun i t ht => own i t (by linarith)
  exact gain.not_ge (private_ends_partition S h a b c d all (N+4) R H (by linarith)
    left right (by linarith) room (by dsimp [H]; linarith [half.trans (min_le_right ..)])
    (by dsimp [H]; linarith [half.trans (min_le_left ..)]))

end Patrolling
