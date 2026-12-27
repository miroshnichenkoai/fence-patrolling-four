import Bound.PassageBudget

namespace Patrolling.Passage

open OrderedPairs Set

private theorem align (T x y z A B C : ℝ) (an : 1/4 ≤ A) (bn : 1/4 ≤ B) (cn : 1/4 ≤ C)
    (xt : |x-T| ≤ 1) (yt : |y-T| ≤ 1) (zt : |z-T| ≤ 1)
    (xy : |x-y| ≤ A+B) (xz : |x-z| ≤ A+C) (yz : |y-z| ≤ B+C) :
    ∃ r, |r-T| ≤ 3/4 ∧ |r-x| ≤ A ∧ |r-y| ≤ B ∧ |r-z| ≤ C := by
  let r := max (T-3/4) (max (x-A) (max (y-B) (z-C)))
  have cap (u) (tu : T-3/4 ≤ u) (xu : x-A ≤ u) (yu : y-B ≤ u) (zu : z-C ≤ u) :
      r ≤ u := max_le tu (max_le xu (max_le yu zu))
  have base : T-3/4 ≤ r := le_max_left ..
  have left : x-A ≤ r := (le_max_left ..).trans (le_max_right ..)
  have mid : y-B ≤ r := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have last : z-C ≤ r := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  simp only [abs_le] at *
  have rt : r ≤ T+3/4 := by apply cap <;> linarith
  have rx : r ≤ x+A := by apply cap <;> linarith
  have ry : r ≤ y+B := by apply cap <;> linarith
  have rz : r ≤ z+C := by apply cap <;> linarith
  refine ⟨r,?_⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

variable {S : Schedule 4} {a b c d : ℝ}

private theorem Rates.block (R : Rates S a b c d) (h : Patrols S)
    (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T=S.L/2)
    (i j k : Fin 4) (all : ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k)
    (x y z A B C P : ℝ) (pp : P < S.L) (an : 1/4 ≤ A) (bn : 1/4 ≤ B) (cn : 1/4 ≤ C)
    (xt : |x-T| ≤ 1) (yt : |y-T| ≤ 1) (zt : |z-T| ≤ 1)
    (xy : |x-y| ≤ A+B) (xz : |x-z| ≤ A+C) (yz : |y-z| ≤ B+C)
    (fence : 5*a ≤ 2*P) (xi : S.pos i x=0) (yj : S.pos j y=0)
    (pa : S.v i*(1/2+A) ≤ P) (pb : S.v j*(1/2+B) ≤ P)
    (pc : S.pos k z+S.v k*(1/2+C) ≤ P) : False := by
  obtain ⟨r,rt,rx,ry,rz⟩ := align T x y z A B C an bn cn xt yt zt xy xz yz
  obtain ⟨l,u,hu,hit⟩ := h S.L ⟨S.L_nonneg i,le_rfl⟩ (r+1/2) (by linarith [(abs_le.mp rt).1])
  have ur : |u-r| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have stay (n : Fin 4) (t q : ℝ) (time : |r-t| ≤ q) :
      S.pos n u ≤ S.pos n t+S.v n*(1/2+q) := by
    have move := (le_abs_self _).trans ((S.speed n u t).trans
      (mul_le_mul_of_nonneg_left ((abs_sub_le u r t).trans (add_le_add ur time)) (S.v_nonneg n)))
    linarith only [move]
  rcases all l with eq | eq | eq | eq <;> rw [eq] at hit
  · have step := stay 0 T (3/4) rt
    rw [R.bottom,mid] at step
    linarith only [step,fence,pp,hit]
  · linarith only [stay i x A rx,pa,pp,hit,xi]
  · linarith only [stay j y B ry,pb,pp,hit,yj]
  · linarith only [stay k z C rz,pc,pp,hit]

def Pinned (S : Schedule 4) (T : ℝ) : Prop :=
  ∃ i, i≠0 ∧ ∀ u, |u-T| ≤ 1/2 → S.pos i u ≤ S.v i/2

def SecondAway (S : Schedule 4) (T : ℝ) : Prop :=
  ∀ u, 2*S.v 1*|u-T| < S.L → S.pos 1 u≠0

def Supported (S : Schedule 4) (T : ℝ) : Prop :=
  SecondAway S T ∨ Pinned S.reflect T

private theorem Rates.guard_range (R : Rates S a b c d)
    (l : Fin 4) (T : ℝ) (guard : ∀ u, |u-T| ≤ 1/2 → S.reflect.pos l u ≤ S.reflect.v l/2)
    (x U : ℝ) (un : 0 ≤ U) (near : |x-T| ≤ 1/2+U) :
    S.L ≤ S.pos l x + d*(1/2+U) := by
  let z := max (T-1/2) (min x (T+1/2))
  have zt : |z-T| ≤ 1/2 := by
    have low : T-1/2 ≤ z := le_max_left ..
    have high : z ≤ T+1/2 := max_le (by linarith) (min_le_right ..)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have zx : |z-x| ≤ U := by
    unfold z
    rw [abs_le]
    simp only [max_def,min_def]
    split_ifs <;> constructor <;> linarith [(abs_le.mp near).1,(abs_le.mp near).2]
  have atZ : S.L-S.pos l z ≤ S.v l/2 := guard z zt
  have mv := (le_abs_self _).trans ((S.speed l z x).trans (mul_le_mul_of_nonneg_left zx (S.v_nonneg l)))
  linarith only [atZ,mv,R.top l,mul_le_mul_of_nonneg_right (R.top l) un]

private theorem joint_radius (x y P : ℝ) (xp : 0 < x) (yp : 0 < y)
    (room : 5*(x+y) ≤ 7*P) : 13/7 ≤ (P/x-1/2)+(P/y-1/2) := by
  have pp : 0 < P := by linarith
  field_simp
  apply le_of_mul_le_mul_right _ (add_pos xp yp)
  linarith only [mul_nonneg pp.le (sq_nonneg (x-y)),
    mul_le_mul_of_nonneg_right room (mul_pos xp yp).le]

set_option maxHeartbeats 2000000 in
theorem Rates.near_limit (R : Rates S a b c d) (h : Patrols S)
    (range : 2*d ≤ 2*a+b+c) (small : 3*d+4*a ≤ 3*b+3*c) (T : ℝ) (late : 6 ≤ T) (mid : S.pos 0 T=S.L/2)
    (i j k : Fin 4) (ni : i≠0) (nj : j≠0) (nk : k≠0)
    (all : ∀ l, l=0 ∨ l=i ∨ l=j ∨ l=k)
    (x y P q : ℝ) (sum : 2*P=a+S.v i+S.v j+S.v k) (pp : P < S.L)
    (xt : |x-T| ≤ 1) (yt : |y-T| ≤ 1) (xy : |x-y| ≤ 1) (xi : S.pos i x=0) (yj : S.pos j y=0)
    (qh : q ≤ 5/14)
    (budget : a*(1/2+q) ≤ P/2-atlasHarmonic (S.v i) d) (zone : q ≤ 1/4 ∨ 12*b ≤ 7*P)
    (short : S.v k=b → 40*P < 61*c → q ≤ 1/5)
    (timing : c ≤ S.v i → 5/2+q ≤ P/S.v j + (P-(S.v i+d)/4)/S.v k)
    (support : Supported S T) (w : ℝ) (wt : |w-T| ≤ q) : S.pos j w ≤ atlasHarmonic (S.v i) d+S.v j/2 := by
  have pi := R.floor i ni
  have pj := R.floor j nj
  have pk := R.floor k nk
  have ti := R.top i
  have tk := R.top k
  have ap := R.pos
  have dp := (ap.trans_le R.ab).trans_le (R.bc.trans R.cd)
  have total : 2*P=a+b+c+d := by
    linarith only [sum,R.total,OrderedPairs.sum_four S.v 0 i j k all,R.bottom]
  have wide : 27*d ≤ 20*P := by linarith only [total,small,range,ap]
  have large : 5*a ≤ 2*P := by linarith only [total,small,R.cd,R.bc]
  let radius (l : Fin 4) := P/S.v l-1/2
  have positive (l) : 0 < S.v l := by
    rcases eq_or_ne l 0 with rfl|ne
    · rw [R.bottom]; exact ap
    exact ap.trans_le (R.ab.trans (R.floor l ne))
  have minRad (l) : 17/20 ≤ radius l := by
    unfold radius; rw [le_sub_iff_add_le,le_div_iff₀ (positive l)]; linarith [R.top l]
  have pay (l) : S.v l*(1/2+radius l) ≤ P := by
    unfold radius
    rw [show 1/2+(P/S.v l-1/2)=P/S.v l by ring,mul_div_cancel₀ _ (positive l).ne']
  have together (low : P ≤ 2*b) (l m : Fin 4) (diff : l≠m) :
      13/7 ≤ radius l+radius m := by
    apply joint_radius _ _ _ (positive l) (positive m)
    have caps : S.v l+S.v m ≤ c+d := by
      by_cases last : l=3
      · have ne : m≠3 := by exact last ▸ Ne.symm diff
        linarith only [R.top l,R.middle m ne]
      linarith only [R.middle l last,R.top m]
    linarith only [caps,total,low,range,R.cd,ap]
  have distinct : i≠j ∧ i≠k ∧ j≠k := by
    have a1 := all 1
    have a2 := all 2
    have a3 := all 3
    omega
  obtain ⟨ij,ik,jk⟩ := distinct
  by_contra! high
  have away (u) (near : |u-w| ≤ 1/2) :
      atlasHarmonic (S.v i) d < S.pos 0 u ∧ atlasHarmonic (S.v i) d < S.pos j u := by
    have ut : |T-u| ≤ 1/2+q := by
      rw [abs_sub_comm]
      exact (abs_sub_le u w T).trans (by linarith)
    have fm := (le_abs_self _).trans ((S.speed 0 T u).trans (mul_le_mul_of_nonneg_left ut (S.v_nonneg 0)))
    rw [mid,R.bottom] at fm
    rw [abs_sub_comm] at near
    have jm := (le_abs_self _).trans ((S.speed j w u).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg j)))
    constructor
    · linarith only [fm,mid,pp,budget]
    · linarith only [jm,high]
  obtain ⟨l,s,hs,zero⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (w+1/2) (by linarith [(abs_le.mp wt).1])
  have sw : |s-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have st : |s-T| ≤ 1/2+q := (abs_sub_le s w T).trans (by linarith)
  have sy : |s-y| ≤ 13/7 := (abs_sub_le s T y).trans (by rw [abs_sub_comm T y]; linarith)
  have hn : 0 ≤ atlasHarmonic (S.v i) d :=
    div_nonneg (mul_nonneg (S.v_nonneg i) dp.le) (add_nonneg (S.v_nonneg i) dp.le)
  have home : S.pos i s=0 := by
    rcases all l with eq | eq | eq | eq <;> rw [eq] at zero
    · linarith only [zero,(away s sw).1,hn]
    · exact zero
    · linarith only [zero,(away s sw).2,hn]
    · exfalso
      have low : P ≤ 2*b := by
        by_contra! long
        have visit (l : Fin 4) (ne : l≠0) : ∃ t, |t-T| ≤ 1 ∧ S.pos l t=0 := by
          rcases all l with e|e|e|e
          · exact (ne e).elim
          · exact ⟨x,xt,by rwa [e]⟩
          · exact ⟨y,yt,by rwa [e]⟩
          · exact ⟨s,by linarith,by rwa [e]⟩
        rcases support with miss|⟨l,nl,guard⟩
        · obtain ⟨t,near,hit⟩ := visit 1 (by decide)
          exact miss t (by
            have step := mul_le_mul_of_nonneg_left near (S.v_nonneg 1)
            rw [show S.v 1=b by simp [R.vel]] at step ⊢
            linarith) hit
        obtain ⟨t,near,hit⟩ := visit l nl
        linarith only [R.guard_range l T guard t (1/2) (by norm_num) (by linarith),hit,wide,pp,dp]
      have xs := (abs_sub_le x T s).trans (by rw [abs_sub_comm T s]; linarith : |x-T|+|T-s| ≤ 13/7)
      exact R.block h T late mid i j k all x y s (radius i) (radius j) (radius k) P pp
        (by linarith [minRad i]) (by linarith [minRad j]) (by linarith [minRad k])
        xt yt (by linarith) (by linarith [together low i j ij]) (xs.trans (together low i k ik))
        (by rw [abs_sub_comm]; exact sy.trans (together low j k jk)) large xi yj
        (pay i) (pay j) (by rw [zero,zero_add]; exact pay k)
  obtain ⟨u,hu,low⟩ : ∃ u, |u-w| ≤ 1/2 ∧ S.pos k u ≤ atlasHarmonic (S.v i) d := by
    obtain ⟨u,hu,least⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith : w-1/2 ≤ w+1/2)) (S.continuous_pos k).continuousOn
    have near : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    refine ⟨u,near,?_⟩
    by_contra! far
    obtain ⟨r,hr,peak⟩ := (S.reflect.wmax_spec 0 (w+1/2)).1
    let A := ({i} : Finset (Fin 4))ᶜ
    let X := max (S.reflect.wmax 0 (w+1/2)) (max (S.reflect.wmax j (w+1/2)) (S.reflect.wmax k (w+1/2)))
    have inside : S.L-atlasHarmonic (S.v i) d > X := by
      have limit (l : Fin 4) (lo : ∀ t, |t-w| ≤ 1/2 → atlasHarmonic (S.v i) d < S.pos l t) :
          S.reflect.wmax l (w+1/2) < S.L-atlasHarmonic (S.v i) d := by
        obtain ⟨v,hv,eq⟩ := (S.reflect.wmax_spec l (w+1/2)).1
        change S.L-S.pos l v=_ at eq
        linarith only [eq,lo v (abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩)]
      exact max_lt (limit 0 (fun t ht => (away t ht).1)) (max_lt (limit j (fun t ht => (away t ht).2))
        (limit k (by intro t ht; exact far.trans_le (least (show t ∈ Icc (w-1/2) (w+1/2) from ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩)))))
    have comp : Aᶜ={i} := compl_compl _
    have nonneg : 0 ≤ X := (S.reflect.inside 0 r).1.trans (peak.le.trans (le_max_left ..))
    have cap := observed_window_border S.reflect h.reflect d R.top A w X nonneg
      (by rw [comp]; norm_num; linarith [(abs_le.mp wt).1]) (by
        intro n hn
        have diff : n≠i := by simpa [A] using hn
        rcases all n with eq | eq | eq | eq <;> first | exact (diff eq).elim | rw [eq]; unfold X; simp)
    rw [comp,Finset.sum_singleton] at cap
    change S.L ≤ X + atlasHarmonic (S.v i) d at cap
    linarith only [inside,cap]
  have share := atlas_harmonic_tangent _ _ (1/2) (S.v_nonneg i) dp.le
  let B := P/S.v j-1/2
  let C := (P-(S.v i+d)/4)/S.v k-1/2
  have jp := ap.trans_le (R.ab.trans pj)
  have kp := ap.trans_le (R.ab.trans pk)
  have bn : radius j ≤ B := by unfold B; rw [le_sub_iff_add_le,le_div_iff₀ jp]; linarith [pay j]
  have cn : 1/4 ≤ C := by
    unfold C; rw [le_sub_iff_add_le,le_div_iff₀ kp]; linarith only [wide,ti,tk,dp]
  have ut : |u-T| ≤ 6/7 := (abs_sub_le u w T).trans (by linarith)
  have fast : c ≤ S.v i := by
    by_contra! slow
    have eq : i=1 := by
      rw [R.vel] at slow
      fin_cases i <;> simp at slow ⊢ <;> first | exact (ni rfl).elim | linarith [R.cd]
    rcases support with away | ⟨l,nl,guard⟩
    · apply away s _ (eq ▸ home)
      rw [show S.v 1=b by simp [R.vel]]
      have bp := R.pos.trans_le R.ab
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left st (by linarith : 0 ≤ 2*b))
      rcases zone with low|low
      · linarith only [mul_le_mul_of_nonneg_left low bp.le,total,pp,R.bc,R.cd,ap]
      · linarith only [mul_le_mul_of_nonneg_left qh bp.le,total,pp,R.bc,R.cd,low,ap]
    rcases all l with eq | eq | eq | eq
    · exact nl eq
    · subst l
      linarith only [R.guard_range i T guard x (1/2) (by norm_num) (by linarith),xi,wide,pp,dp]
    · subst l
      linarith only [R.guard_range j T guard y (1/2) (by norm_num) (by linarith),yj,wide,pp,dp]
    · subst l
      linarith only [R.guard_range k T guard u (5/14) (by norm_num) (by linarith),low,wide,pp,dp,ti,share,
        total,small,R.bc,R.cd,ap,show S.v i=b by simp [eq,R.vel]]
  have su : |s-u| ≤ 1 := (abs_sub_le s w u).trans (by rw [abs_sub_comm w u]; linarith)
  have yu : |y-u| ≤ B+C := by
    apply (abs_sub_le y T u).trans
    have raw := (abs_sub_le u w T).trans (add_le_add hu wt)
    rw [abs_sub_comm T u]
    unfold B C
    linarith only [raw,yt,timing fast]
  have overlap : |s-y| ≤ radius i+radius j := by
    rcases le_or_gt P (2*b) with low|long
    · exact sy.trans (together low i j ij)
    have previous (l : Fin 4) (lc : 61*S.v l ≤ 40*P) : 41/40 ≤ radius l := by
      unfold radius; rw [le_sub_iff_add_le,le_div_iff₀ (positive l)]; linarith
    rcases le_or_gt (61*S.v i) (40*P) with li|li
    · linarith [previous i li,minRad j]
    rcases le_or_gt (61*S.v j) (40*P) with lj|lj
    · linarith [previous j lj,minRad i]
    have kb : S.v k=b := by
      have vel : S.v 1=b := by simp [R.vel]
      rcases all 1 with e|e|e|e
      · contradiction
      · rw [e] at vel; linarith
      · rw [e] at vel; linarith
      exact e ▸ vel
    have big : 40*P < 61*c := by
      by_cases last : i=3
      · have ne : j≠3 := by exact last ▸ Ne.symm ij
        linarith [R.middle j ne]
      linarith [R.middle i last]
    apply (abs_sub_le s T y).trans
    rw [abs_sub_comm T y]
    linarith only [st,yt,short kb big,minRad i,minRad j]
  apply R.block h T late mid i j k all s y u (radius i) B C P pp (by linarith [minRad i])
    (by linarith [minRad j]) cn (by linarith) yt (by linarith)
    (by linarith [overlap]) (by linarith [minRad i]) yu large home yj (pay i)
  · unfold B
    rw [show 1/2+(P/S.v j-1/2)=P/S.v j by ring, mul_div_cancel₀ _ jp.ne']
  · unfold C
    rw [show 1/2+((P-(S.v i+d)/4)/S.v k-1/2)=(P-(S.v i+d)/4)/S.v k by ring, mul_div_cancel₀ _ kp.ne']
    linarith

end Patrolling.Passage
