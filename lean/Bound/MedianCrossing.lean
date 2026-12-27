import Bound.ObservedBorder
import Bound.OrderedPairs.MedianTargets

namespace Patrolling.Passage

open OrderedPairs Set

structure Rates (S : Schedule 4) (a b c d : ℝ) : Prop where
  vel : S.v = ![a,b,c,d]
  pos : 0 < a
  ab : a ≤ b
  bc : b ≤ c
  cd : c ≤ d

variable {S : Schedule 4} {a b c d : ℝ}

theorem Rates.reflect (R : Rates S a b c d) : Rates S.reflect a b c d :=
  ⟨R.vel,R.pos,R.ab,R.bc,R.cd⟩

theorem Rates.top (R : Rates S a b c d) (i : Fin 4) : S.v i ≤ d := by
  rw [R.vel]; fin_cases i <;> simp <;> linarith [R.ab,R.bc,R.cd]

theorem Rates.middle (R : Rates S a b c d) (i : Fin 4) (ne : i≠3) : S.v i ≤ c := by
  rw [R.vel]; fin_cases i <;> first | exact (ne rfl).elim | simp <;> linarith [R.ab,R.bc]

theorem Rates.floor (R : Rates S a b c d) (i : Fin 4) (ne : i≠0) : b ≤ S.v i := by
  rw [R.vel]; fin_cases i <;> first | exact (ne rfl).elim | simp <;> linarith [R.bc,R.cd]

theorem Rates.total (R : Rates S a b c d) : (∑ i,S.v i) = a+b+c+d := by
  rw [R.vel,Fin.sum_univ_four]; rfl

theorem Rates.bottom (R : Rates S a b c d) : S.v 0=a := by simp [R.vel]

theorem Rates.last (R : Rates S a b c d) : S.v 3=d := by simp [R.vel]

noncomputable def switchCost (b c d : ℝ) : ℝ :=
  atlasHarmonic b d + atlasHarmonic c d + d/2

theorem remaining : ∀ i j : Fin 4, i≠j → i≠0 → j≠0 → ∃ k : Fin 4,
    k≠0 ∧ i≠k ∧ j≠k ∧ ({0,i,j} : Finset (Fin 4))ᶜ={k} ∧ ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k := by
  decide

theorem Rates.share (R : Rates S a b c d) (i : Fin 4) :
    S.v i/2 ≤ atlasHarmonic (S.v i) d ∧ atlasHarmonic (S.v i) d ≤ d/2 := by
  have dp := ((R.pos.trans_le R.ab).trans_le R.bc).trans_le R.cd
  have den := add_pos_of_nonneg_of_pos (S.v_nonneg i) dp
  unfold atlasHarmonic
  rw [le_div_iff₀ den,div_le_iff₀ den]
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left (R.top i) (S.v_nonneg i)],
    by nlinarith only [mul_le_mul_of_nonneg_right (R.top i) dp.le]⟩

theorem Rates.cost (R : Rates S a b c d) (i j k : Fin 4)
    (all : ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k) :
    atlasHarmonic (S.v i) d + atlasHarmonic (S.v j) d + atlasHarmonic (S.v k) d =
      switchCost b c d := by
  let f (n : Fin 4) := atlasHarmonic (S.v n) d
  have eq := OrderedPairs.sum_four f 0 i j k all
  have sum : (∑ l,f l)=f 0+atlasHarmonic b d+atlasHarmonic c d+d/2 := by
    have dd := le_antisymm (R.share 3).2 (by simpa only [R.last] using (R.share 3).1)
    rw [Fin.sum_univ_four]
    change f 0+f 1+f 2+atlasHarmonic (S.v 3) d=_
    rw [dd]
    unfold f
    rw [R.vel]; rfl
  change f i+f j+f k=_
  unfold switchCost
  linarith

theorem balanced_share (a i j k d P : ℝ) (ap : 0 < a) (ai : 0 ≤ i) (aj : 0 ≤ j) (ak : 0 ≤ k)
    (kd : k ≤ d) (id' : i ≤ d) (bal : d ≤ 2*a+j) (gap : 6*d+4*a ≤ 3*i+3*j+3*k)
    (sum : 2*P=a+i+j+k) (leader : i=d ∨ j=d ∨ k=d) :
    2*atlasHarmonic a j+atlasHarmonic i d+atlasHarmonic k d ≤ P := by
  have dn := ak.trans kd
  have dd := atlas_harmonic_tangent d d (1/2) dn dn
  have first := atlas_harmonic_tangent a j (5/8) ap.le aj
  rcases leader with high|high|high
  · rw [high]
    linarith only [first,dd,atlas_harmonic_tangent k d (7/13) ak dn,high,kd,bal,gap,sum,ap]
  · linarith only [atlas_harmonic_tangent a j (12/19) ap.le aj,
      atlas_harmonic_tangent i d (10/19) ai dn,atlas_harmonic_tangent k d (10/19) ak dn,
      id',kd,high,gap,sum,ap]
  · rw [high]
    linarith only [first,dd,atlas_harmonic_tangent i d (7/13) ai dn,high,id',bal,gap,sum,ap]

theorem Rates.slow_switch (R : Rates S a b c d) (h : Patrols S)
    (small : 3*a ≤ b ∨ 3*d+4*a ≤ 3*b+3*c ∧ d ≤ 2*a+b) (i : Fin 4) (ne : i≠0) (s t : ℝ)
    (late : 6 ≤ s) (near : |s-t| ≤ 1) (zero : S.pos 0 s=0) (hit : S.pos i t=0) :
    S.L ≤ switchCost b c d ∨ S.L ≤ (∑ l,S.v l)/2 := by
  have cap := pair_border_bound S h d R.top 0 i ne.symm s t (by push_cast; linarith) near zero hit
  have ap := R.pos
  have ib := R.floor i ne
  have ip := (ap.trans_le R.ab).trans_le ib
  unfold pairBorderCost at cap
  rw [R.bottom,max_eq_right (R.ab.trans ib)] at cap
  by_cases fast : 3*a ≤ S.v i
  · left
    obtain ⟨j,k,jk,_,_,_,_,all⟩ := fin4_others 0 i ne.symm
    have sum := R.cost i j k (by intro l; have := all l; tauto)
    have comp : ((Finset.univ : Finset (Fin 4)).erase 0).erase i = {j,k} := by
      ext x; simp; specialize all x; grind
    have cheap : 2*a*S.v i/(a+S.v i) ≤ S.v i/2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right fast ip.le]
    rw [comp,Finset.sum_pair jk,max_eq_left cheap] at cap
    change S.L ≤ S.v i/2 + (atlasHarmonic (S.v j) d + atlasHarmonic (S.v k) d) at cap
    linarith only [cap,sum,(R.share i).1]
  right
  obtain ⟨gap,bal⟩ := small.resolve_left (by intro sm; exact fast (sm.trans ib))
  obtain ⟨j,k,jk,_,_,_,_,all⟩ := fin4_others 0 i ne.symm
  have comp : ((Finset.univ : Finset (Fin 4)).erase 0).erase i = {j,k} := by
    ext x; simp; specialize all x; grind
  rw [comp,Finset.sum_pair jk] at cap
  have sum := OrderedPairs.sum_four S.v 0 i j k (by intro l; have := all l; tauto)
  rw [R.bottom] at sum
  have total := sum.symm.trans R.total
  have leader : S.v j=d ∨ S.v i=d ∨ S.v k=d := by
    rcases all 3 with eq|eq|eq|eq
    · exact Or.inl (eq ▸ R.last)
    · exact Or.inr (Or.inr (eq ▸ R.last))
    · contradiction
    · exact Or.inr (Or.inl (eq ▸ R.last))
  have price := balanced_share a (S.v j) (S.v i) (S.v k) d ((∑ l,S.v l)/2) ap
    (S.v_nonneg j) (S.v_nonneg i) (S.v_nonneg k) (R.top k) (R.top j) (by linarith)
    (by linarith) (by linarith) leader
  have pay : S.v i/2 ≤ 2*a*S.v i/(a+S.v i) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge fast) ip.le]
  rw [max_eq_right pay] at cap
  change S.L ≤ 2*a*S.v i/(a+S.v i) + (atlasHarmonic (S.v j) d + atlasHarmonic (S.v k) d) at cap
  unfold atlasHarmonic at cap price
  rw [←mul_div_assoc,←mul_assoc] at price
  exact cap.trans (by rwa [←add_assoc])

private theorem Rates.other_switch (R : Rates S a b c d) (h : Patrols S)
    (i j : Fin 4) (ij : i≠j) (ni : i≠0) (nj : j≠0) (s t N : ℝ)
    (late : 6 ≤ s) (ns : N+2 ≤ s) (near : |s-t| ≤ 1)
    (zi : S.pos i s=0) (zj : S.pos j t=0) (side : ∀ w, N ≤ w → S.pos 0 w ≤ S.L/2)
    (long : switchCost b c d < S.L) (dl : d < S.L) : False := by
  obtain ⟨k,_,_,_,comp,all⟩ := remaining i j ij ni nj
  obtain ⟨u,us,_,pi,pj⟩ := pair_visit_center (S.v_nonneg i) (S.v_nonneg j) near
  rw [←handoffReach_eq] at pi pj
  have price := handoff_reach_mean _ _ (S.v_nonneg i) (S.v_nonneg j)
  let X := max ((S.v i+S.v j)/2) (S.L/2)
  have low : (S.v i+S.v j)/2 ≤ X := le_max_left ..
  have high : S.L/2 ≤ X := le_max_right ..
  have first := S.wmax_le_of_visit i zi (u+1/2)
  have last := S.wmax_le_of_visit j zj (u+1/2)
  rw [add_sub_add_right_eq_sub] at first last
  obtain ⟨w,hw,eq⟩ := (S.wmax_spec 0 (u+1/2)).1
  have lim := observed_window_border S h d R.top {0,i,j} u X
    (by linarith [S.L_nonneg i]) (by rw [comp]; norm_num; linarith [(abs_le.mp us).1]) (by
      intro l hl
      rcases (show l=0 ∨ l=i ∨ l=j by simpa using hl) with e | e | e <;> rw [e]
      · exact eq ▸ (side w (by linarith [hw.1,(abs_le.mp us).1])).trans high
      · linarith only [first,pi,price,low]
      · linarith only [last,pj,price,low])
  rw [comp,Finset.sum_singleton] at lim
  have sum := R.cost i j k all
  change S.L ≤ X + atlasHarmonic (S.v k) d at lim
  unfold X at lim
  rw [max_def] at lim
  split at lim <;>
    linarith only [lim,long,dl,sum,(R.share i).1,(R.share j).1,(R.share k).2]

theorem Rates.crosses (R : Rates S a b c d) (h : Patrols S)
    (small : 3*a ≤ b ∨ 3*d+4*a ≤ 3*b+3*c ∧ d ≤ 2*a+b) (gain : (∑ i,S.v i)/2 < S.L)
    (long : switchCost b c d < S.L) (dl : d < S.L) (N : ℝ) : ∃ u, N ≤ u ∧ S.L/2 < S.pos 0 u := by
  by_contra! side
  obtain ⟨i,j,_,switch⟩ := four_agents_recurrent_mixed_root S h gain
  obtain ⟨ij,s,t,late,st,ts,zi,zj,_⟩ := switch (max 6 (N+2))
  obtain ⟨ls,ns⟩ := max_le_iff.mp late
  have near : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases fi : i=0
  · subst i; exact (R.slow_switch h small j ij.symm s t ls near zi zj).elim long.not_ge gain.not_ge
  by_cases fj : j=0
  · subst j; exact (R.slow_switch h small i ij t s (ls.trans st) (by rwa [abs_sub_comm]) zj zi).elim long.not_ge gain.not_ge
  exact R.other_switch h i j ij fi fj s t N ls ns near zi zj side long dl

theorem Rates.midpoint (R : Rates S a b c d) (h : Patrols S)
    (small : 3*a ≤ b ∨ 3*d+4*a ≤ 3*b+3*c ∧ d ≤ 2*a+b) (gain : (∑ i,S.v i)/2 < S.L)
    (long : switchCost b c d < S.L) (dl : d < S.L) (N : ℝ) : ∃ T, N ≤ T ∧ S.pos 0 T=S.L/2 := by
  obtain ⟨s,ns,low⟩ := R.reflect.crosses h.reflect small gain long dl N
  change S.L/2 < S.L-S.pos 0 s at low
  obtain ⟨t,st,hi⟩ := R.crosses h small gain long dl s
  obtain ⟨u,hu,hit⟩ := intermediate_value_Icc st (S.continuous_pos 0).continuousOn
    (show S.L/2 ∈ Icc (S.pos 0 s) (S.pos 0 t) from ⟨by linarith,hi.le⟩)
  exact ⟨u,ns.trans hu.1,hit⟩

theorem Rates.local_pin (R : Rates S a b c d) (h : Patrols S)
    (gain : (∑ i,S.v i)/2 < S.L) (T H : ℝ) (late : 6 ≤ T)
    (hn : 0 ≤ H) (hupp : H ≤ 1) (mid : S.pos 0 T=S.L/2)
    (ban : ∀ i j : Fin 4, i≠j → ∀ s t, |s-T| ≤ H+1/2 → |t-T| ≤ H+1/2 → |s-t| ≤ 1 →
      S.pos i s=0 → S.pos j t=0 → False) :
    ∃ i, i≠0 ∧ ∀ u, |u-T| ≤ H → S.pos i u ≤ S.v i/2 := by
  have same (i j : Fin 4) (s t : ℝ) (hs : |s-T| ≤ H+1/2) (ht : |t-T| ≤ H+1/2)
      (st : s ≤ t) (zi : S.pos i s=0) (zj : S.pos j t=0) : i=j := by
    by_contra diff
    obtain ⟨x,y,k,ki,sx,xy,yt,tight,zx,zy,_⟩ := consecutive_between S h 0 ⟨le_rfl,S.L_nonneg i⟩
      i s t (by linarith [(abs_le.mp hs).1]) st zi ⟨j,Ne.symm diff,zj⟩
    have inside (u) (su : s ≤ u) (ut : u ≤ t) : |u-T| ≤ H+1/2 :=
      abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp ht).2]⟩
    exact ban i k ki.symm x y
      (inside x sx (xy.trans yt)) (inside y (sx.trans xy) yt)
      (abs_le.mpr ⟨by linarith,by linarith⟩) zx zy
  have serve (u) (hu : |u-T| ≤ H) : ∃ i w, |w-T| ≤ H+1/2 ∧ S.pos i w=0 ∧ S.pos i u ≤ S.v i/2 := by
    obtain ⟨i,w,hw,eq⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (u+1/2) (by linarith [(abs_le.mp hu).1])
    have uw : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have mv := (le_abs_self _).trans ((S.speed i u w).trans (mul_le_mul_of_nonneg_left uw (S.v_nonneg i)))
    exact ⟨i,w,abs_le.mpr ⟨by linarith [hw.1,(abs_le.mp hu).1],by linarith [hw.2,(abs_le.mp hu).2]⟩,eq,
      by linarith⟩
  obtain ⟨i,s,hs,zi,low⟩ := serve T (by simpa using hn)
  have ni : i≠0 := by intro eq; rw [eq,mid,R.bottom] at low; linarith [R.total,R.ab,R.bc,R.cd,R.pos]
  refine ⟨i,ni,fun u hu => ?_⟩
  obtain ⟨j,t,ht,zj,small⟩ := serve u hu
  have eq : i=j := (le_total s t).elim (fun st => same i j s t hs ht st zi zj)
    (fun ts => (same j i t s ht hs ts zj zi).symm)
  exact eq.symm ▸ small

end Patrolling.Passage
