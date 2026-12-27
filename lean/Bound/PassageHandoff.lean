import Bound.PassageConflict

namespace Patrolling.Passage

open OrderedPairs Set

private theorem clip (u T B q t w : ℝ) (bound : 1/2-q ≤ B)
    (ht : |t-T| ≤ 1) (hw : |w-max (T-B) (min u (T+B))| ≤ 1/2) :
    |w-t| ≤ 1/2+|u-t| ∨ |w-t| ≤ 1-q ∨ |w-T| ≤ q := by
  by_contra! no
  obtain ⟨dist,far,out⟩ := no
  obtain ⟨lo,hi⟩ := abs_le.mp hw
  obtain ⟨tl,th⟩ := abs_le.mp ht
  rcases le_total w t with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at dist far
    have low : w < T-q := by rcases lt_abs.mp out with h | h <;> linarith
    have strict : w+1/2 < min u (T+B) :=
      lt_min (by linarith [neg_le_abs (u-t)]) (by linarith)
    linarith [strict.trans_le (le_max_right (T-B) _)]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at dist far
    have high : T+q < w := by rcases lt_abs.mp out with h | h <;> linarith
    have strict : max (T-B) (min u (T+B)) < w-1/2 :=
      max_lt (by linarith) ((min_le_left ..).trans_lt (by linarith [le_abs_self (u-t)]))
    linarith

variable {S : Schedule 4} {a b c d : ℝ}

private theorem Rates.visitor (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T=S.L/2) (support : Supported S T)
    (i j k : Fin 4) (ni : i≠0) (nj : j≠0) (nk : k≠0)
    (all : ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k)
    (x y P u B : ℝ) (sum : 2*P=a+S.v i+S.v j+S.v k) (pp : P < S.L)
    (xt : |x-T| ≤ 1) (yt : |y-T| ≤ 1) (xy : |x-y| ≤ 1) (xi : S.pos i x=0) (yj : S.pos j y=0)
    (price : S.v j*(1/2+|u-y|) ≤ P-atlasHarmonic (S.v k) d)
    (cost : a*(1/2+B) = P/2-atlasHarmonic (S.v k) d) :
    S.wmax j (max (T-B) (min u (T+B))+1/2) ≤ P-atlasHarmonic (S.v k) d := by
  obtain ⟨w,hw,peak⟩ := (S.wmax_spec j (max (T-B) (min u (T+B))+1/2)).1
  rw [←peak]
  have mv := (le_abs_self _).trans (S.speed j w y)
  rw [yj,sub_zero] at mv
  have win : |w-max (T-B) (min u (T+B))| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  obtain ⟨q,r,first,second,rn,rh,rq,spare,budget,zone,short,timing⟩ := R.credit range small i j k ni nj nk all P sum
  have bound : 1/2-q ≤ B := by apply le_of_mul_le_mul_left _ R.pos; linarith only [first,cost]
  rcases clip u T B q y w bound yt win with p | p | p
  · exact mv.trans ((mul_le_mul_of_nonneg_left p (S.v_nonneg j)).trans price)
  · exact mv.trans ((mul_le_mul_of_nonneg_left p (S.v_nonneg j)).trans second)
  · let z := max (T-r) (min w (T+r))
    have times : |z-T| ≤ r ∧ |w-z| ≤ q-r := by
      obtain ⟨wl,wh⟩ := abs_le.mp p
      unfold z; rw [abs_le,abs_le,max_def,min_def]
      split_ifs <;> constructor <;> constructor <;> linarith
    have close := R.near_limit h range small T late mid i j k ni nj nk all x y P r
      sum pp xt yt xy xi yj rh budget zone short timing support z times.1
    have step := (le_abs_self _).trans ((S.speed j w z).trans (mul_le_mul_of_nonneg_left times.2 (S.v_nonneg j)))
    linarith only [spare,close,step]

theorem Rates.no_change (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (gain : (∑ i,S.v i)/2 < S.L)
    (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T = S.L/2) (support : Supported S T)
    (i j : Fin 4) (ne : i≠j) (s t : ℝ) (hs : |s-T| ≤ 1) (ht : |t-T| ≤ 1) (near : |s-t| ≤ 1)
    (zi : S.pos i s=0) (zj : S.pos j t=0) : False := by
  let P := (a+b+c+d)/2
  have above : P < S.L := by rwa [R.total] at gain
  have cp := (R.pos.trans_le R.ab).trans_le R.bc
  have dp := cp.trans_le R.cd
  have miss (u) (close : |u-T| ≤ 1) : S.pos 0 u≠0 := by
    intro hit
    have mv := (le_abs_self _).trans ((S.speed 0 T u).trans
      (mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm] : |T-u| ≤ 1) (S.v_nonneg 0)))
    rw [mid,hit,R.bottom] at mv
    linarith [R.total,R.ab,R.bc,R.cd]
  have ni : i≠0 := by rintro rfl; exact miss s hs zi
  have nj : j≠0 := by rintro rfl; exact miss t ht zj
  obtain ⟨k,nk,_,_,comp,all⟩ := remaining i j ne ni nj
  have sum := OrderedPairs.sum_four S.v 0 i j k all
  rw [R.total,R.bottom] at sum
  have total : 2*P=a+S.v i+S.v j+S.v k := by unfold P; linarith
  obtain ⟨u,us,_,iu,ju⟩ := pair_visit_center (S.v_nonneg i) (S.v_nonneg j) near
  rw [←handoffReach_eq] at iu ju
  have share := atlas_harmonic_tangent _ _ (1/2) (S.v_nonneg k) dp.le
  have pair : (S.v i+S.v j)/2 ≤ P-atlasHarmonic (S.v k) d := by linarith [R.floor k nk,R.pos,range,R.cd]
  have allowed := (handoff_reach_mean _ _ (S.v_nonneg i) (S.v_nonneg j)).trans pair
  let B := (P/2-atlasHarmonic (S.v k) d)/a-1/2
  have cost : a*(1/2+B) = P/2-atlasHarmonic (S.v k) d := by
    have pos := R.pos
    unfold B; field_simp; ring
  have bn : 0 ≤ B := by
    apply le_of_mul_le_mul_left _ R.pos
    linarith only [cost,total,sum,R.top k,small,R.pos,share]
  let z := max (T-B) (min u (T+B))
  have zt : |z-T| ≤ B := by
    have low : T-B ≤ z := le_max_left ..
    have high : z ≤ T+B := max_le (by linarith) (min_le_right ..)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have after : T-2 ≤ z := (le_min (by linarith [(abs_le.mp us).1,(abs_le.mp hs).1])
    (by linarith : T-2 ≤ T+B) : T-2 ≤ min u (T+B)).trans (le_max_right ..)
  let X := (S.L+P)/2-atlasHarmonic (S.v k) d
  have cover : P-atlasHarmonic (S.v k) d ≤ X := by unfold X; linarith
  have limit := observed_window_border S h d R.top {0,i,j} z X
    (by linarith [S.v_nonneg i,S.v_nonneg j]) (by rw [comp]; norm_num; linarith) (by
      intro l hl
      rcases (show l=0 ∨ l=i ∨ l=j by simpa using hl) with eq | eq | eq <;> rw [eq]
      · have mv := S.wmax_le_of_visit 0 mid (z+1/2)
        rw [add_sub_add_right_eq_sub,R.bottom] at mv
        unfold X
        linarith only [mv,cost,mul_le_mul_of_nonneg_left zt R.pos.le]
      · exact (R.visitor h range small T late mid support j i k nj ni nk (by grind) t s P u B
          (by linarith) above ht hs (by rwa [abs_sub_comm]) zj zi (iu.trans allowed) cost).trans cover
      · exact (R.visitor h range small T late mid support i j k ni nj nk all s t P u B
          total above hs ht near zi zj (ju.trans allowed) cost).trans cover)
  rw [comp,Finset.sum_singleton] at limit
  change S.L ≤ X + atlasHarmonic (S.v k) d at limit
  unfold X at limit
  linarith only [limit,above]

theorem Rates.pinned (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (gain : (∑ i,S.v i)/2 < S.L)
    (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T = S.L/2) (support : Supported S T) :
    Pinned S T := by
  apply R.local_pin h gain T (1/2) late (by norm_num) (by norm_num) mid
  norm_num
  exact R.no_change h range small gain T late mid support

theorem Rates.both (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (gain : (∑ i,S.v i)/2 < S.L)
    (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T = S.L/2) :
    Pinned S T ∧ Pinned S.reflect T := by
  have flip : S.reflect.pos 0 T=S.reflect.L/2 := by change S.L-S.pos 0 T=S.L/2; linarith
  by_cases away : SecondAway S T
  · have left := R.pinned h range small gain T late mid (Or.inl away)
    refine ⟨left,R.reflect.pinned h.reflect range small gain T late flip (Or.inr ?_)⟩
    obtain ⟨l,nl,guard⟩ := left
    refine ⟨l,nl,fun u hu => ?_⟩
    change S.L-(S.L-S.pos l u) ≤ S.v l/2
    linarith only [guard u hu]
  have other : SecondAway S.reflect T := by
    unfold SecondAway at away
    push Not at away
    obtain ⟨u,ut,zero⟩ := away
    intro w wt eq
    change S.L-S.pos 1 w=0 at eq
    change 2*S.v 1*|w-T| < S.L at wt
    have mv := (le_abs_self _).trans ((S.speed 1 w u).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le w T u) (S.v_nonneg 1)))
    rw [zero,abs_sub_comm T u] at mv
    linarith only [mv,eq,ut,wt]
  have right := R.reflect.pinned h.reflect range small gain T late flip (Or.inl other)
  exact ⟨R.pinned h range small gain T late mid (Or.inr right),right⟩

end Patrolling.Passage
