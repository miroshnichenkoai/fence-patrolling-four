import Bound.GuardedMidpoint
import Bound.OrderedPairs.OnePrivateEnd

namespace Patrolling

open Set

theorem equal_fast_slow_reach (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ab : a ≤ b) (bd : b ≤ d) (dp : 0 < d)
    (t X : ℝ) (late : 3 ≤ t) (nn : 0 ≤ X)
    (one : S.wmax 0 (t+1/2) ≤ X) (two : S.wmax 1 (t+1/2) ≤ X) : S.L ≤ X+d := by
  have cap (i) : S.v i ≤ d := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := observed_window_border S h d cap {0,1} t X nn (by
    rw [show ({0,1} : Finset (Fin 4))ᶜ={2,3} by decide]; norm_num; linarith) (by
    intro i hi
    rcases (show i=0 ∨ i=1 by simpa using hi) with rfl | rfl <;> assumption)
  rw [show ({0,1} : Finset (Fin 4))ᶜ={2,3} by decide,vs] at bound
  have eq : d*d/(d+d)=d/2 := by field_simp; ring
  simp [eq] at bound
  linarith

private theorem slow_separation (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (s t : ℝ) (late : 6 ≤ s)
    (z : S.pos 0 s=0) (e : S.pos 1 t=0) : 1 < |s-t| := by
  by_contra! close
  have cap (i) : S.v i ≤ d := by rw [vs]; fin_cases i <;> simp <;> linarith
  have H := pair_border_bound S h d cap 0 1 (by decide) s t (by norm_num; linarith) close z e
  have dp := (ap.trans_le ab).trans_le bd
  have eq : d*d/(d+d)=d/2 := by field_simp; ring
  have harm : 2*a*b/(a+b) ≤ (a+b)/2 := by
    apply (div_le_iff₀ (by linarith)).mpr; nlinarith only [sq_nonneg (a-b)]
  have univ : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simp [vs,pairBorderCost,univ,eq,max_eq_right ab] at H
  rcases max_choice (b/2) (2*a*b/(a+b)) with left | right <;> linarith

private theorem sole_guard (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (T : ℝ) (late : 8 ≤ T)
    (away : ∀ i, i=2 ∨ i=3 → ∀ u, |u-T| ≤ 1 → S.pos i u≠0) :
    ∃ i j : Fin 4, ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∧
      ∀ k u, |u-T| ≤ 1 → S.pos k u=0 → k=i := by
  have slow (k u) (near : |u-T| ≤ 1) (z : S.pos k u=0) : k=0 ∨ k=1 := by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> first | decide | exact (away _ (by decide) _ near z).elim
  have conflict (s t) (hs : |s-T| ≤ 1) (ht : |t-T| ≤ 1) (zs : S.pos 0 s=0) (zt : S.pos 1 t=0) : False := by
    have between (u : ℝ) (lower : min s t ≤ u) (upper : u ≤ max s t) :
        S.pos 2 u≠0 ∧ S.pos 3 u≠0 := by
      have near : |u-T| ≤ 1 := by
        rw [abs_le] at hs ht ⊢
        rcases le_total s t with le | le <;> simp [min_eq_left le,max_eq_right le,min_eq_right le,max_eq_left le] at lower upper <;>
          constructor <;> linarith
      exact ⟨away _ (by decide) _ near,away _ (by decide) _ near⟩
    obtain ⟨ls,us⟩ := abs_le.mp hs; obtain ⟨lt,ut⟩ := abs_le.mp ht
    rcases le_total s t with order | order
    · obtain ⟨u,v,su,uv,vt,close,one,two⟩ := pair_between S h 0 ⟨le_rfl,S.L_nonneg 0⟩ 0 1 s t
        (by linarith) order zs zt (by
          intro k y n0 n1 lo hi
          have off := between y ((min_le_left ..).trans lo.le) (hi.le.trans (le_max_right ..))
          rcases fin4_cases k with rfl | rfl | rfl | rfl <;> tauto)
      have far := slow_separation S h a b d vs ap ab bd gain u v (by linarith) one two
      exact far.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    · obtain ⟨u,v,tu,uv,vs',close,two,one⟩ := pair_between S h 0 ⟨le_rfl,S.L_nonneg 0⟩ 1 0 t s
        (by linarith) order zt zs (by
          intro k y n1 n0 lo hi
          have off := between y ((min_le_right ..).trans lo.le) (hi.le.trans (le_max_left ..))
          rcases fin4_cases k with rfl | rfl | rfl | rfl <;> tauto)
      have far := slow_separation S h a b d vs ap ab bd gain v u (by linarith) one two
      exact far.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨k,s,hs,z⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (T+1/2) (by linarith)
  have st : |s-T| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rcases slow k s st z with rfl | rfl
  · refine ⟨0,1,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro i u near hit
    exact (slow i u near hit).resolve_right (fun eq => conflict s u st near z (eq ▸ hit))
  · refine ⟨1,0,Or.inr ⟨rfl,rfl⟩,?_⟩
    intro i u near hit
    exact (slow i u near hit).resolve_left (fun eq => conflict u s near st (eq ▸ hit) z)

private theorem guarded_radius (S : Schedule 4) (h : Patrols S) (i : Fin 4)
    (T : ℝ) (late : 7 ≤ T) (own : ∀ k u, |u-T| ≤ 1 → S.pos k u=0 → k=i)
    (t : ℝ) (near : |t-T| ≤ 1/2) : S.pos i t ≤ S.v i/2 := by
  obtain ⟨k,s,hs,eq⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ (t+1/2) (by linarith [(abs_le.mp near).1])
  have dt : |t-s| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have id := own k s (by rw [abs_sub_comm]; linarith only [abs_sub_le T t s,dt,abs_sub_comm T t,near]) eq
  subst k
  have move := (S.speed i t s).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg i))
  simpa only [eq,sub_zero,abs_of_nonneg (S.inside i t).1,mul_one_div] using move

private theorem no_fast_handoff (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d) (balance : d ≤ a+b)
    (i j k : Fin 4) (roles : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) (fast : k=2 ∨ k=3)
    (s t u e : ℝ) (late : 7 ≤ u) (ep : 0 < e) (gain : (a+b)/2+d+e < S.L)
    (su : |s-u| ≤ 1) (tu : |t-u| ≤ 1) (st : |s-t| ≤ 1)
    (z : S.pos i s=0) (f : S.pos k t=0) (y : S.pos j u ≤ S.v i/2+e) : False := by
  let r := max (s-1/2) (max (t-1/2) (u-1/2))
  have rs : |r-s| ≤ 1/2 := by
    rw [abs_le] at su tu st ⊢; dsimp [r]; simp only [max_def]; split_ifs <;> constructor <;> linarith
  have rt : |r-t| ≤ 1/2 := by
    rw [abs_le] at su tu st ⊢; dsimp [r]; simp only [max_def]; split_ifs <;> constructor <;> linarith
  have ru : |r-u| ≤ 1/2 := by
    rw [abs_le] at su tu st ⊢; dsimp [r]; simp only [max_def]; split_ifs <;> constructor <;> linarith
  have cap (n) : S.v n ≤ d := by rw [vs]; fin_cases n <;> simp <;> linarith
  let X := (a+b+d)/2+e
  have large : d ≤ X := by dsimp [X]; linarith
  have base (n : Fin 4) (v) (near : |r-v| ≤ 1/2) :
      S.wmax n (r+1/2) ≤ S.pos n v+S.v n := by
    have H := S.wmax_le_of_visit n (s₀:=v) rfl (r+1/2)
    rw [add_sub_add_right_eq_sub] at H
    linarith only [H,mul_le_mul_of_nonneg_left near (S.v_nonneg n)]
  have sum : S.v i+S.v j=a+b := by rw [vs]; rcases roles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [add_comm]
  have hi : S.wmax i (r+1/2) ≤ X := by linarith [base i s rs,cap i]
  have hj : S.wmax j (r+1/2) ≤ X := by dsimp [X]; linarith only [base j u ru,cap j,y,sum]
  have hk : S.wmax k (r+1/2) ≤ X := by linarith [base k t rt,cap k]
  have H := observed_window_border S h d cap {i,j,k} r X (by linarith) (by
    have size : (({i,j,k} : Finset (Fin 4))ᶜ.card:ℝ) ≤ 4 := by exact_mod_cast (show _ ≤ 4 from Finset.card_le_univ _)
    linarith [(abs_le.mp ru).1]) (by
      intro n hn
      rcases (show n=i ∨ n=j ∨ n=k by simpa using hn) with rfl | rfl | rfl <;> assumption)
  have dp := (ap.trans_le ab).trans_le bd
  have dd : d*d/(d+d)=d/2 := by field_simp; ring
  have cost : (∑ n∈({i,j,k} : Finset (Fin 4))ᶜ,S.v n*d/(S.v n+d))=d/2 := by
    rw [vs]; rcases roles with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases fast with rfl | rfl
    all_goals first
      | rw [show ({_,_,_} : Finset (Fin 4))ᶜ={3} by decide,Finset.sum_singleton]; exact dd
      | rw [show ({_,_,_} : Finset (Fin 4))ᶜ={2} by decide,Finset.sum_singleton]; exact dd
  rw [cost] at H; dsimp [X] at H; linarith

private theorem guard_change (S : Schedule 4) (h : Patrols S) (i k : Fin 4) (s t u : ℝ)
    (late : 7 ≤ u) (su : |s-u| ≤ 1) (tu : |t-u| ≤ 1)
    (z : S.pos i s=0) (ne : k≠i) (hit : S.pos k t=0) :
    ∃ j x y, j≠i ∧ |x-u| ≤ 1 ∧ |y-u| ≤ 1 ∧ |x-y| ≤ 1 ∧ S.pos i x=0 ∧ S.pos j y=0 := by
  rw [abs_le] at su tu
  rcases le_total s t with st | ts
  · obtain ⟨x,y,j,ji,sx,xy,yt,close,p,q,_⟩ := consecutive_between S h 0 ⟨le_rfl,S.L_nonneg i⟩ i s t
      (by linarith [su.1]) st z ⟨k,ne,hit⟩
    exact ⟨j,x,y,ji,by rw [abs_le]; constructor <;> linarith [su.1,tu.2],
      by rw [abs_le]; constructor <;> linarith [su.1,tu.2],by rw [abs_le]; constructor <;> linarith,p,q⟩
  · obtain ⟨x,hx,p,first⟩ := S.first_visit i 0 t s ⟨s,⟨ts,le_rfl⟩,z⟩
    have xu : |x-u| ≤ 1 := abs_le.mpr ⟨by linarith [tu.1,hx.1],by linarith [su.2,hx.2]⟩
    rcases le_or_gt x (t+1) with close | long
    · exact ⟨k,x,t,ne,xu,abs_le.mpr tu,abs_le.mpr ⟨by linarith [hx.1],by linarith⟩,p,hit⟩
    obtain ⟨j,y,hy,q⟩ := h 0 ⟨le_rfl,S.L_nonneg i⟩ x (by linarith [tu.1])
    have band : y∈Icc t s := ⟨by linarith [hy.1],by linarith [hy.2,hx.2]⟩
    refine ⟨j,x,y,?_,xu,abs_le.mpr ⟨by linarith [tu.1,band.1],by linarith [su.2,band.2]⟩,
      abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1]⟩,p,q⟩
    exact fun eq => hy.2.not_ge (first y band (eq ▸ q))

set_option maxHeartbeats 1500000 in
theorem equal_fast_joint_reach (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L)
    (balance : d ≤ a+b)
    (t : ℝ) (late : 8 ≤ t) : min (S.pos 2 t) (S.pos 3 t) ≤ d := by
  by_contra! high
  have dp := (ap.trans_le ab).trans_le bd
  have away (i : Fin 4) (fast : i=2 ∨ i=3) (u : ℝ) (near : |u-t| ≤ 1) : S.pos i u≠0 := by
    have mv := (abs_le.mp ((S.speed i u t).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg i)))).1
    rw [vs,mul_one] at mv
    rcases fast with rfl | rfl <;> change -d ≤ _ at mv <;> linarith [(lt_min_iff.mp high).1,(lt_min_iff.mp high).2]
  obtain ⟨i,j,who,own⟩ := sole_guard S h a b d vs ap ab bd gain t late away
  have pin := guarded_radius S h i t (by linarith) own
  have speed : S.v i ≤ b ∧ S.v i+S.v j=a+b := by
    rw [vs]; rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [ab,add_comm]
  let e := (S.L-d-(a+b)/2)/2
  have ep : 0 < e := by dsimp [e]; linarith
  have slow_test (u : ℝ) (ut : |u-t| ≤ 1/2)
      (one : S.wmax i (u+1/2) ≤ (a+b)/2+e) (two : S.wmax j (u+1/2) ≤ (a+b)/2+e) : False := by
    have result : S.L ≤ (a+b)/2+e+d := by
      apply equal_fast_slow_reach S h a b d vs ab bd dp u _ (by linarith [(abs_le.mp ut).1]) (by linarith)
      all_goals rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption
    dsimp [e] at result; linarith
  have reach : min (S.pos 2 t) (S.pos 3 t)-d/2 > S.v i/2 := by
    linarith only [high,bd,speed.1]
  obtain ⟨x,above,below⟩ := exists_between (lt_min reach (show S.v i/2 < S.v i/2+e by linarith))
  have xsmall := below.trans_le (min_le_left ..)
  have xlo : 0 ≤ x := by linarith [S.v_nonneg i]
  obtain ⟨k,u,hu,hit⟩ := h x ⟨xlo,by linarith [min_le_left (S.pos 2 t) (S.pos 3 t),(S.inside 2 t).2]⟩
    (t+1/2) (by linarith)
  have half : |u-t| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have small := pin u half
  have slow : k=0 ∨ k=1 := by
    have mov := (abs_le.mp ((S.speed k u t).trans (mul_le_mul_of_nonneg_left half (S.v_nonneg k)))).1
    rw [vs] at mov
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · change -(d*(1/2)) ≤ _ at mov; linarith [min_le_left (S.pos 2 t) (S.pos 3 t)]
    · change -(d*(1/2)) ≤ _ at mov; linarith [min_le_right (S.pos 2 t) (S.pos 3 t)]
  have nj : k≠i := by intro eq; rw [eq] at hit; linarith
  have id : k=j := by rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  subst k
  have guard (k : Fin 4) (v : ℝ) (vu : |v-u| ≤ 1) (z : S.pos k v=0) : k=i := by
    by_contra ne
    obtain ⟨m,s,hs,sz⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (u+1/2) (by linarith [hu.1])
    have su : |s-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have mId := own m s (by linarith only [abs_sub_le s u t,su,half]) sz
    subst m
    obtain ⟨l,y,w,li,yu,wu,close,p,q⟩ := guard_change S h i k s v u (by linarith [hu.1])
      (by linarith) vu sz ne z
    by_cases fast : l=2 ∨ l=3
    · exact no_fast_handoff S h a b d vs ap ab bd balance i j l who fast y w u e
        (by linarith [hu.1]) ep (by dsimp [e]; linarith) yu wu close p q
        (by linarith [below.trans_le (min_le_right ..)])
    have id : l=j := by rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    subst l
    rcases who with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact close.not_gt (slow_separation S h a b d vs ap ab bd gain y w (by linarith [hu.1,(abs_le.mp yu).1]) p q)
    · rw [abs_sub_comm] at close
      exact close.not_gt (slow_separation S h a b d vs ap ab bd gain w y (by linarith [hu.1,(abs_le.mp wu).1]) q p)
  have first : S.wmax i (u+1/2) ≤ (a+b)/2+e := by
    obtain ⟨⟨v,hv,eq⟩,_⟩ := S.wmax_spec i (u+1/2)
    have vu : |v-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have bound := guarded_radius S h i u (by linarith [hu.1]) guard v vu
    linarith [speed.1]
  have second := S.wmax_le_of_visit j hit (u+1/2)
  rw [sub_self,abs_zero] at second
  have upper : S.wmax j (u+1/2) ≤ (a+b)/2+e := by linarith [below.trans_le (min_le_right ..),speed.2]
  exact slow_test u (by linarith) first upper

private theorem left_guard_at_test (S : Schedule 4) (h : Patrols S) (a b d T : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t) (gain : (a+b)/2+d < S.L)
    (late : 10 ≤ T) (mid : S.pos 0 T=S.L/2)
    (u : ℝ) (near : |u-T| ≤ 1/2) (high : b/2 < S.pos 1 u) : S.pos 2 u ≤ d/2 := by
  obtain ⟨j,r,hr,z⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (u+1/2) (by linarith [(abs_le.mp near).1])
  have ru : |r-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have rt : |r-T| ≤ 1 := by linarith only [ru,near,abs_sub_le r u T]
  have zr : S.pos 2 r=0 := by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · have low := (abs_le.mp ((S.speed 0 r T).trans (mul_le_mul_of_nonneg_left rt (S.v_nonneg 0)))).1
      rw [vs,mid,z] at low; change -(a*1) ≤ 0-S.L/2 at low; linarith
    · have low := (abs_le.mp ((S.speed 1 r u).trans (mul_le_mul_of_nonneg_left ru (S.v_nonneg 1)))).1
      rw [vs,z] at low; change -(b*(1/2)) ≤ 0-S.pos 1 u at low; linarith
    · exact z
    · linarith [ord r,(S.inside 2 r).1]
  have cap := (abs_le.mp ((S.speed 2 r u).trans (mul_le_mul_of_nonneg_left ru (S.v_nonneg 2)))).1
  rw [vs,zr] at cap; change -(d*(1/2)) ≤ 0-S.pos 2 u at cap; linarith

private theorem midpoint_test (S : Schedule 4) (h : Patrols S) (a b d T H p : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t) (gain : (a+b)/2+d < S.L)
    (pl : d/2 < p) (pr : p < H) (width : (a+b)/2 < S.L-2*p)
    (range : ∀ u, 8 ≤ u → H ≤ S.pos 3 u) (late : 10 ≤ T) (mid : S.pos 0 T=S.L/2) :
    ∃ u∈Icc (T-1/2) (T+1/2), S.pos 1 u ≤ p := by
  obtain ⟨i,u,hu,visit⟩ := h p ⟨by linarith,by linarith⟩ (T+1/2) (by linarith)
  have w : |u-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  refine ⟨u,⟨by linarith [hu.1],hu.2.le⟩,?_⟩
  by_contra! high
  have left := left_guard_at_test S h a b d T vs ap ab bd ord gain late mid u w (by linarith)
  have slow := (abs_le.mp ((S.speed 0 u T).trans (mul_le_mul_of_nonneg_left w (S.v_nonneg 0)))).1
  rw [vs,mid] at slow
  change -(a*(1/2)) ≤ S.pos 0 u-S.L/2 at slow
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> linarith [range u (by linarith [hu.1])]

private theorem midpoint_crossing (S : Schedule 4) (h : Patrols S) (a b d T p : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (balance : d ≤ a+b) (late : 10 ≤ T) (mid : S.pos 0 T=S.L/2)
    (pl : d/2 < p) (width : (a+b)/2 < S.L-2*p)
    (pin : ∀ w, |w-T| ≤ 1/2 → S.pos 1 w∈Icc p (S.L-p) → S.pos 2 w ≤ d/2 ∧ S.L-d/2 ≤ S.pos 3 w)
    (u v : ℝ) (hu : u∈Icc (T-1/2) (T+1/2)) (hv : v∈Icc (T-1/2) (T+1/2))
    (uv : u ≤ v) (one : S.pos 1 u ≤ p) (two : S.L-p ≤ S.pos 1 v) : False := by
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc uv (S.continuous_pos 1).continuousOn
    (show p∈Icc (S.pos 1 u) (S.pos 1 v) from ⟨one,by linarith⟩)
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc hs.2 (S.continuous_pos 1).continuousOn
    (show S.L-p∈Icc (S.pos 1 s) (S.pos 1 v) from ⟨by linarith,two⟩)
  apply ordered_interior_tests S h 2 3 (by decide) T p (S.L-p) s t (by linarith) _ _ _ _ _ _ _ _ _ _ _
    ⟨hu.1.trans hs.1,hs.2.trans hv.2⟩ ⟨hu.1.trans (hs.1.trans ht.1),ht.2.trans hv.2⟩ ht.1 eq hit
  all_goals rw [vs]; simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  all_goals first | exact pin | norm_num; first | assumption | constructor <;> linarith | linarith

private theorem fixed_midpoint_side (S : Schedule 4) (h : Patrols S) (a b d H : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (balance : d ≤ a+b) (far : d/2 < H)
    (range : ∀ u, 8 ≤ u → H ≤ S.pos 3 u)
    (side : ∀ u, 10 ≤ u → S.L/2 ≤ S.pos 0 u) : False := by
  let R := min H (S.L/2)
  have room : d/2 < R := lt_min far (by linarith)
  have left : PrivateEnd S 1 2 10 R := by
    intro i u late near
    have x := near.trans_le (min_le_left ..)
    have y := near.trans_le (min_le_right ..)
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact (y.not_ge (side u late)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (x.not_ge (range u (by linarith))).elim
  have cost : b*(d-b)/(b+d) ≤ a := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show d-b ≤ a by linarith) (ap.le.trans ab),
      mul_nonneg ap.le (ap.le.trans (ab.trans bd))]
  have cap := one_private_end_partition S h 1 2 0 3 (by decide) 10 R (by norm_num) left
    (by simpa [vs] using bd) (by simpa [vs] using room) (by simpa [vs,min_eq_left (ab.trans bd)] using cost)
  rw [vs,Fin.sum_univ_four] at cap
  change S.L ≤ (a+b+d+d)/2 at cap; linarith

private theorem ordered_equal_fast_bound (S : Schedule 4) (h : Patrols S) (a b d : ℝ)
    (vs : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (balance : d ≤ a+b) : S.L ≤ (a+b)/2+d := by
  by_contra! gain
  let H := S.L-d
  have far : d/2 < H := by dsimp [H]; linarith
  let σ := Equiv.swap (2:Fin 4) 3
  let Z := S.reflect.reindex σ
  have hz : Patrols Z := h.reflect.reindex σ
  have vz : Z.v=![a,b,d,d] := by funext i; change S.v (σ i)=_; rw [vs]; fin_cases i <;> rfl
  have oz (t) : Z.pos 2 t ≤ Z.pos 3 t := sub_le_sub_left (ord t) _
  have range (t) (late : 8 ≤ t) : H ≤ S.pos 3 t := by
    have bound := equal_fast_joint_reach Z hz a b d vz ap ab bd gain balance t late
    rw [min_eq_left (oz t)] at bound
    change S.L-S.pos 3 t ≤ _ at bound
    dsimp [H]; linarith
  have remote (t) (late : 8 ≤ t) : H ≤ Z.pos 3 t := by
    have bound := equal_fast_joint_reach S h a b d vs ap ab bd gain balance t late
    rw [min_eq_left (ord t)] at bound
    change S.L-d ≤ S.L-S.pos 2 t; linarith
  have never (t : ℝ) (late : 10 ≤ t) : S.pos 0 t≠S.L/2 := by
    intro mid
    obtain ⟨p,pl,small⟩ := exists_between (lt_min far (show d/2 < (S.L-(a+b)/2)/2 by linarith))
    have width : (a+b)/2 < S.L-2*p := by linarith [small.trans_le (min_le_right ..)]
    have pr := small.trans_le (min_le_left ..)
    have zm : Z.pos 0 t=Z.L/2 := by change S.L-S.pos 0 t=S.L/2; linarith
    obtain ⟨u,hu,one⟩ := midpoint_test S h a b d t H p vs ap ab bd ord gain pl pr width range late mid
    obtain ⟨v,hv,two⟩ := midpoint_test Z hz a b d t H p vz ap ab bd oz gain pl pr width remote late zm
    change S.L-S.pos 1 v ≤ p at two
    have pin (w : ℝ) (near : |w-t| ≤ 1/2) (inside : S.pos 1 w∈Icc p (S.L-p)) :
        S.pos 2 w ≤ d/2 ∧ S.L-d/2 ≤ S.pos 3 w := by
      have L := left_guard_at_test S h a b d t vs ap ab bd ord gain late mid w near (by linarith [inside.1])
      have R := left_guard_at_test Z hz a b d t vz ap ab bd oz gain late zm w near
        (by change b/2 < S.L-S.pos 1 w; linarith [inside.2])
      change S.L-S.pos 3 w ≤ d/2 at R
      exact ⟨L,by linarith⟩
    rcases le_total u v with uv | vu
    · exact midpoint_crossing S h a b d t p vs ap ab bd balance late mid pl width pin u v hu hv uv one (by linarith)
    · apply midpoint_crossing Z hz a b d t p vz ap ab bd balance late zm pl width _ v u hv hu vu two
        (by change S.L-p ≤ S.L-S.pos 1 u; linarith)
      intro w near inside
      change S.L-S.pos 1 w∈Icc p (S.L-p) at inside
      obtain ⟨L,R⟩ := pin w near ⟨by linarith [inside.2],by linarith [inside.1]⟩
      change S.L-S.pos 3 w ≤ d/2 ∧ S.L-d/2 ≤ S.L-S.pos 2 w
      constructor <;> linarith
  rcases le_total (S.L/2) (S.pos 0 10) with right | left
  · apply fixed_midpoint_side S h a b d H vs ap ab bd gain balance far range
    intro u late
    by_contra! low
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc' late (S.continuous_pos 0).continuousOn
      (show S.L/2 ∈ Icc (S.pos 0 u) (S.pos 0 10) from ⟨low.le,right⟩)
    exact never w hw.1 eq
  · apply fixed_midpoint_side Z hz a b d H vz ap ab bd gain balance far remote
    intro u late
    change S.L/2 ≤ S.L-S.pos 0 u
    by_contra! high
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc late (S.continuous_pos 0).continuousOn
      (show S.L/2 ∈ Icc (S.pos 0 10) (S.pos 0 u) from ⟨left,by linarith⟩)
    exact never w hw.1 eq

private theorem stationary_smallest_case (a b d : ℝ) (an : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ d) (zero : 0=a) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  obtain ⟨P,pat,v,len⟩ := partition_attains_nonnegative (![a,b,d,d] : Fin 4 → ℝ)
    (by intro i; fin_cases i <;> simp <;> linarith)
  rw [Fin.sum_univ_four] at len; change P.L=(a+b+d+d)/2 at len
  refine ⟨⟨P,pat,v,by linarith⟩,?_⟩
  rintro l ⟨S,h,vs,rfl⟩
  have cap := four_agents_of_zero_speed S h 0 (by simp [vs,zero])
  rw [vs,Fin.sum_univ_four] at cap; change S.L ≤ (a+b+d+d)/2 at cap; linarith

theorem equal_fast_window_greatest (a b d : ℝ) (an : 0 ≤ a) (ab : a ≤ b)
    (bd : b ≤ d) (balance : d ≤ a+b) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  rcases an.eq_or_lt with zero | ap
  · exact stationary_smallest_case a b d an ab bd zero
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  rw [show a+b+2*d=a+b+d+d by ring]
  apply greatest_of_partition_bound a b d d ap bp dp dp
  intro S h vs
  let T := S.sort2 2 3 (by simp [vs])
  have patrol : Patrols T := h.sort2 (by decide) _
  have ord (t) : T.pos 2 t ≤ T.pos 3 t := by simp [T,Schedule.sort2]
  have bound := ordered_equal_fast_bound T patrol a b d vs ap ab bd ord balance
  change S.L ≤ _ at bound; linarith

private theorem equal_fast_outside (a b d : ℝ) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (wide : a+b < d) (tall : a+d < 2*b)
    (gap : borderExcess b d ≤ a ∨ (b+d)*borderExcess a d ≤ (d-b)^2) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  have bound : IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![d,d,a,b] ∧ S.L=L} ((2*d+a+b)/2) := by
    rcases gap with room | sq
    · have e : borderExcess b d*(b+d)=b*(d-b) := div_mul_cancel₀ _ (by linarith)
      have en : 0 ≤ borderExcess b d := div_nonneg (mul_nonneg bp.le (sub_nonneg.mpr bd)) (by linarith)
      apply equal_fast_switch_greatest a b d ap ab bd room
      nlinarith only [e,mul_le_mul_of_nonneg_right ab en,mul_le_mul_of_nonneg_left
        (show d-b ≤ b by linarith) bp.le,mul_self_le_mul_self bp.le (show b ≤ d-a by linarith)]
    · apply equal_fast_small_traverser_greatest a b d ap ab bd sq
      have eq : borderExcess a d*(a+d)=a*(d-a) := div_mul_cancel₀ _ (by linarith)
      have nn : 0 ≤ borderExcess a d := div_nonneg (mul_nonneg ap.le (by linarith)) (by linarith)
      have less : a*(d-a) ≤ (d-b)^2 := by nlinarith only [eq,sq,mul_le_mul_of_nonneg_right ab nn]
      have low : 3*a ≤ b := by
        by_contra! no
        have aa : 0 < (d-b)*(3*a-b) := mul_pos (by linarith) (by linarith)
        nlinarith only [less,aa,mul_pos ap (show 0 < d-a-b by linarith),
          mul_pos (show 0 < d-b by linarith) (show 0 < 2*b-a-d by linarith)]
      linarith
  rw [show a+b+2*d=a+b+d+d by ring]
  apply greatest_of_partition_bound a b d d ap bp dp dp
  intro S h vs
  let σ := (Equiv.swap (0:Fin 4) 2).trans (Equiv.swap 1 3)
  have vel : (S.reindex σ).v=![d,d,a,b] := by funext i; change S.v (σ i)=_; rw [vs]; fin_cases i <;> rfl
  have upper : S.L ≤ (2*d+a+b)/2 := bound.2 ⟨S.reindex σ,h.reindex σ,vel,rfl⟩
  linarith

theorem equal_leaders_greatest (a b d : ℝ) (an : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ d)
    (range : borderExcess b d ≤ a ∨ (b+d)*borderExcess a d ≤ (d-b)^2 ∨ 2*b ≤ a+d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  rcases le_or_gt d (a+b) with small | tall
  · exact equal_fast_window_greatest a b d an ab bd small
  rcases le_or_gt (2*b) (a+d) with high | low
  · exact equal_fast_sorted_greatest a b d an ab (by linarith) high
  rcases an.eq_or_lt with zero | ap
  · exact stationary_smallest_case a b d an ab bd zero
  apply equal_fast_outside a b d ap ab bd tall low
  rcases range with room | gap | high
  · exact Or.inl room
  · exact Or.inr gap
  · linarith

theorem equal_leaders_all_ratios (a b d : ℝ) (an : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ d) (close : a^2+b^2 ≤ 4*a*b) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  apply equal_leaders_greatest a b d an ab bd
  rcases le_or_gt (2*b) (a+d) with high | low
  · exact Or.inr (Or.inr high)
  left
  apply (div_le_iff₀ (by linarith : 0 < b+d)).mpr
  nlinarith only [close,mul_le_mul_of_nonneg_left low.le (sub_nonneg.mpr ab)]

end Patrolling
