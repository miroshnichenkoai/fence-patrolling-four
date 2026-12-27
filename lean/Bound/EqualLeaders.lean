import Bound.ResidualMidpoint

namespace Patrolling

open Set

private theorem centered_reach (S : Schedule 4) (i : Fin 4) (T : ℝ) :
    S.wmax i (T+1/2) ≤ S.pos i T+S.v i/2 := by
  simpa only [sub_self,abs_zero,add_zero,mul_one_div] using
    S.wmax_le_of_visit i (s₀:=T) rfl (T+1/2)

private theorem slow_dip (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (T : ℝ) (late : 3 ≤ T) (small : S.pos 1 T ≤ a/2)
    (gain : (a+b)/2+d < S.L) : b/2 < S.pos 0 T := by
  by_contra! low
  have one := centered_reach S 0 T
  have two := centered_reach S 1 T
  rw [show S.v 0=a by simp [v]] at one
  rw [show S.v 1=b by simp [v]] at two
  exact gain.not_ge (equal_fast_slow_reach S h a b d v ab bd (ap.trans_le (ab.trans bd))
    T _ late (by linarith) (by linarith) (by linarith))

private theorem far_test (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (low : ∀ t, 6 ≤ t → S.pos 0 t ≤ S.L/2)
    (T : ℝ) (late : 7 ≤ T) (small : S.pos 1 T ≤ (a+d)/2) :
    ∃ t, |t-T| ≤ 1/2 ∧ (a+b+d)/2 < S.pos 2 t := by
  obtain ⟨⟨t,ht,eq⟩,_⟩ := S.wmax_spec 2 (T+1/2)
  refine ⟨t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  by_contra! no
  have one := centered_reach S 0 T
  have two := centered_reach S 1 T
  rw [show S.v 0=a by simp [v]] at one
  rw [show S.v 1=b by simp [v]] at two
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have comp : ({0,1,2} : Finset (Fin 4))ᶜ={3} := by decide
  let X := max ((a+b+d)/2) ((S.L+a)/2)
  have lower : (a+b+d)/2 ≤ X := le_max_left ..
  have upper : (S.L+a)/2 ≤ X := le_max_right ..
  have bound := observed_window_border S h d cap {0,1,2} T X (by linarith)
    (by rw [comp]; norm_num; linarith) (by
      intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by simpa using hi) with rfl | rfl | rfl <;> linarith [low T (by linarith)])
  have dp := ap.trans_le (ab.trans bd)
  rw [comp,Finset.sum_singleton,show S.v 3=d by simp [v],show d*d/(d+d)=d/2 by field_simp; ring] at bound
  dsimp [X] at bound; rw [max_def] at bound; split at bound <;> linarith

private theorem fast_away (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (wide : a+b < d) (gain : (a+b)/2+d < S.L)
    (low : ∀ t, 6 ≤ t → S.pos 0 t ≤ S.L/2)
    (T : ℝ) (late : 8 ≤ T) (small : S.pos 1 T ≤ a) :
    ∀ w, |w-T| ≤ 1 → 0 < S.pos 2 w := by
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  have vb : S.v 1=b := by simp [v]
  have vl : S.v 2=d := by simp [v]
  let R := (a+b)/(2*d)
  have rn : 0 ≤ R := by dsimp [R]; positivity
  have rh : R ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*d)).mpr (by linarith)
  have time : d*R=(a+b)/2 := by dsimp [R]; field_simp
  have limit : a+b*(1-R) ≤ (a+d)/2 := by
    apply (mul_le_mul_iff_right₀ dp).mp
    nlinarith only [congrArg (fun z : ℝ => b*z) time,mul_nonneg (sub_nonneg.mpr bd) (sub_nonneg.mpr wide.le)]
  have left (w : ℝ) (near : |w-T| ≤ 1) : 0 < S.pos 2 w := by
    let s := max (T-(1-R)) (w-R)
    have st : |s-T| ≤ 1-R ∧ |s-w| ≤ R := by
      rw [abs_le] at near
      dsimp [s]; rw [max_def]; split <;> simp only [abs_le] <;> exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
    have mv := (abs_le.mp ((S.speed 1 s T).trans (mul_le_mul_of_nonneg_left st.1 (S.v_nonneg 1)))).2
    rw [vb] at mv
    obtain ⟨r,hr,hit⟩ := far_test S h a b d v ap ab bd gain low s (by linarith [(abs_le.mp st.1).1]) (by linarith)
    have rw' : |r-w| ≤ 1/2+R := by linarith only [hr,st.2,abs_sub_le r s w]
    have move := (abs_le.mp ((S.speed 2 r w).trans (mul_le_mul_of_nonneg_left rw' (S.v_nonneg 2)))).2
    rw [vl] at move; linarith
  exact left

private theorem no_dip (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (wide : a+b < d) (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (low : ∀ t, 6 ≤ t → S.pos 0 t ≤ b/2)
    (T : ℝ) (late : 8 ≤ T) : a < S.pos 1 T := by
  by_contra! small
  have bp := ap.trans_le ab
  have dp := bp.trans_le bd
  have va : S.v 0=a := by simp [v]
  have vb : S.v 1=b := by simp [v]
  have vl : S.v 2=d := by simp [v]
  have loose (t) (ht : 6 ≤ t) : S.pos 0 t ≤ S.L/2 := by linarith [low t ht]
  have left := fast_away S h a b d v ap ab bd wide gain loose T late small
  have pin (u : ℝ) (near : |u-T| ≤ 1/2) : S.pos 0 u ≤ a/2 := by
    obtain ⟨i,w,hw,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (u+1/2) (by linarith [(abs_le.mp near).1])
    have wu : |u-w| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.2],by linarith [hw.1]⟩
    have wt : |w-T| ≤ 1 := by linarith only [abs_sub_le w u T,abs_sub_comm w u,wu,near]
    have wl : 6 ≤ w := by linarith [(abs_le.mp wt).1]
    have zero : S.pos 0 w=0 := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact hit
      · exact ((slow_dip S h a b d v ap ab bd w (by linarith) (by linarith) gain).not_ge (low w wl)).elim
      · linarith [left w wt]
      · linarith [left w wt,ord w]
    have mv := (abs_le.mp ((S.speed 0 u w).trans (mul_le_mul_of_nonneg_left wu (S.v_nonneg 0)))).2
    rw [va,zero] at mv; linarith
  have force (u : ℝ) (near : |u-T| ≤ 1/2) : (a+b)/2 < S.pos 2 u := by
    obtain ⟨r,hr,hit⟩ := far_test S h a b d v ap ab bd gain loose u (by linarith [(abs_le.mp near).1])
      (by
        have mv := (abs_le.mp ((S.speed 1 u T).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg 1)))).2
        rw [vb] at mv; linarith)
    have mv := (abs_le.mp ((S.speed 2 r u).trans (mul_le_mul_of_nonneg_left hr (S.v_nonneg 2)))).2
    rw [vl] at mv; linarith
  obtain ⟨p,pl,ph⟩ := exists_between (lt_min (show a/2 < S.L-d-b/2 by linarith)
    (show a/2 < (a+b)/2 by linarith))
  obtain ⟨i,u,hu,atP⟩ := h p ⟨by linarith,by linarith [ph.trans_le (min_le_left ..)]⟩ (T+1/2) (by linarith)
  have ut : |u-T| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · linarith [pin u ut]
  · have one := centered_reach S 0 u
    have two := centered_reach S 1 u
    rw [va] at one; rw [vb] at two
    have bound := equal_fast_slow_reach S h a b d v ab bd dp u (p+b/2)
      (by linarith [(abs_le.mp ut).1]) (by linarith) (by linarith [low u (by linarith [(abs_le.mp ut).1])]) (by linarith)
    linarith [ph.trans_le (min_le_left ..)]
  · linarith [force u ut,ph.trans_le (min_le_right ..)]
  · linarith [force u ut,ord u,ph.trans_le (min_le_right ..)]

private theorem left_fast_limit (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a < b) (bd : b ≤ d)
    (wide : a+b < d) (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (low : ∀ t, 6 ≤ t → S.pos 0 t ≤ b/2)
    (T : ℝ) (late : 9 ≤ T) : S.pos 2 T ≤ (a+b+d)/2 := by
  by_contra! high
  let W := Icc (T-1/2) (T+1/2)
  have lower (u : ℝ) (hu : u∈W) : (a+b)/2 < S.pos 2 u := by
    have dt : |T-u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
    have mv := (abs_le.mp ((S.speed 2 T u).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 2)))).2
    rw [show S.v 2=d by simp [v]] at mv; linarith
  obtain ⟨r,hr,least⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : T-1/2 ≤ T+1/2)) (S.continuous_pos 1).continuousOn
  rw [isMinOn_iff] at least
  have large := no_dip S h a b d v ap ab.le bd wide gain ord low r (by linarith [hr.1])
  have visit (x : ℝ) (hx : x∈Icc 0 S.L) (one : x < S.pos 1 r) (two : x < (a+b)/2) :
      ∃ u∈W, S.pos 0 u=x := by
    obtain ⟨i,u,hu,hit⟩ := h x hx (T+1/2) (by linarith)
    have mem : u∈W := ⟨by linarith [hu.1],hu.2.le⟩
    refine ⟨u,mem,?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact hit
    · linarith [least u mem]
    · linarith [lower u mem]
    · linarith [lower u mem,ord u]
  obtain ⟨p,pl,ph⟩ := exists_between (lt_min large (show a < (a+b)/2 by linarith))
  obtain ⟨u,hu,z⟩ := visit 0 ⟨le_rfl,S.L_nonneg 0⟩ (by linarith) (by linarith)
  obtain ⟨w,hw,eq⟩ := visit p ⟨by linarith,by linarith [ph.trans_le (min_le_right ..)]⟩
    (ph.trans_le (min_le_left ..)) (ph.trans_le (min_le_right ..))
  have dt : |w-u| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1,hu.2],by linarith [hw.2,hu.1]⟩
  have mv := (abs_le.mp ((S.speed 0 w u).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg 0)))).2
  rw [show S.v 0=a by simp [v],eq,z] at mv; linarith

private theorem low_left_impossible (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a < b) (bd : b ≤ d)
    (wide : a+b < d) (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (low : ∀ t, 6 ≤ t → S.pos 0 t ≤ b/2) : False := by
  have va : S.v 0=a := by simp [v]
  have vb : S.v 1=b := by simp [v]
  have vl : S.v 2=d := by simp [v]
  have vr : S.v 3=d := by simp [v]
  let R := S.L-(a+b+d)/2
  have room : d/2 < R := by dsimp [R]; linarith
  have own : PrivateEnd S.reflect 1 3 9 R := by
    intro i u late near
    change S.L-S.pos i u < S.L-(a+b+d)/2 at near
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · linarith [low u (by linarith)]
    · exact Or.inl rfl
    · linarith [left_fast_limit S h a b d v ap ab bd wide gain ord low u late]
    · exact Or.inr rfl
  have gap : b*(d-b)/(2*(b+d)) ≤ (d-b)/2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ d by linarith) (sub_nonneg.mpr bd)]
  have right (u : ℝ) (late : 13 ≤ u) : (a+b)/2 < S.pos 1 u ∧ (a+b)/2 < S.pos 3 u := by
    have h1 := private_end_reach S.reflect h.reflect 1 3 9 R (by norm_num) own (show 0 < S.v 1 by linarith)
      (show S.v 1 ≤ S.v 3 by linarith) (show S.v 3/2 < R by linarith) u (by linarith)
    change S.L-S.pos 1 u ≤ (S.v 1+S.v 3)/2 ∧
      S.L-S.pos 3 u ≤ (S.v 1+S.v 3)/2+S.v 1*(S.v 3-S.v 1)/(2*(S.v 1+S.v 3)) at h1
    rw [vb,vr] at h1; constructor <;> linarith [h1.1,h1.2]
  have total : (∑ i,S.v i)/2 < S.L := by rw [Fin.sum_univ_four,va,vb,vl,vr]; linarith
  obtain ⟨t,late,bad⟩ := pair_split_fails_late S h total 0 2 1 3 (by decide) 13
  obtain ⟨⟨z,hz,zero⟩,s,hs,r,hr,same⟩ := private_end_window S.reflect h.reflect 1 3 9 R t own
    (show S.v 1/2 < R by linarith) (show S.v 3/2 < R by linarith) (by norm_num) (by linarith)
  change S.L-S.pos 1 z=0 ∨ S.L-S.pos 3 z=0 at zero
  change S.L-S.pos 1 s=S.L-S.pos 3 r at same
  have fill (x : ℝ) (xn : 0 ≤ x) (xs : x ≤ (a+b)/2) :
      ∃ u∈Icc t (t+1), S.pos 0 u=x ∨ S.pos 2 u=x := by
    obtain ⟨i,u,hu,hit⟩ := h x ⟨xn,by linarith⟩ (t+1) (by linarith)
    have mem : u∈Icc t (t+1) := ⟨by linarith [hu.1],hu.2.le⟩
    have big := right u (late.trans mem.1)
    refine ⟨u,mem,?_⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact Or.inl hit
    · linarith [big.1]
    · exact Or.inr hit
    · linarith [big.2]
  rcases bad with miss | apart | miss | apart
  · obtain ⟨u,hu,e⟩ := fill 0 le_rfl (by linarith)
    exact e.elim (miss u hu).1 (miss u hu).2
  · have tt : t∈Icc t (t+1) := ⟨le_rfl,by linarith⟩
    rcases OrderedPairs.separated_of_no_meet (S.continuous_pos 0) (S.continuous_pos 2)
        (by linarith : t ≤ t+1) apart with ⟨y,l,r⟩ | ⟨y,l,r⟩
    · obtain ⟨u,hu,e⟩ := fill (min y ((a+b)/2)) (le_min (by linarith [l t tt,(S.inside 0 t).1])
        (by linarith)) (min_le_right ..)
      rw [min_def] at e; split at e <;> rcases e with e | e <;> linarith [l u hu,r u hu,low u (by linarith [hu.1])]
    · obtain ⟨u,hu,e⟩ := fill y (by linarith [l t tt,(S.inside 2 t).1])
        (by linarith [r t tt,low t (by linarith)])
      rcases e with e | e <;> linarith [l u hu,r u hu]
  · rcases zero with e | e
    · exact (miss z hz).1 (by linarith)
    · exact (miss z hz).2 (by linarith)
  · exact apart s hs r hr (by linarith)

private theorem left_returns (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a ≤ b) (bd : b ≤ d)
    (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (side : ∀ t, 6 ≤ t → S.pos 0 t < S.L/2) (T : ℝ) (late : 6 ≤ T) :
    ∃ t, T ≤ t ∧ S.pos 0 t=0 := by
  by_contra! no
  have bound := shared_guard_speed_bound S h 0 1 2 3 (by decide) (by rw [Fin.sum_univ_four])
    (by simpa [v] using ap.trans_le ab) (by simpa [v] using ab) (by simpa [v] using bd)
    (by simpa [v] using bd) T (by
      intro i t ht z
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact (no t ht z).elim
      · exact Or.inl z
      · exact Or.inr z
      · exact Or.inr (by linarith [ord t,(S.inside 2 t).1])) (by
      intro i t ht z
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · linarith [side t (late.trans ht)]
      · exact Or.inl z
      · exact Or.inr (by linarith [ord t,(S.inside 3 t).2])
      · exact Or.inr z)
  rw [v,Fin.sum_univ_four] at bound
  change S.L ≤ (a+b+d+d)/2 at bound
  linarith

private theorem barrier (S : Schedule 4) (h : Patrols S)
    (a b d : ℝ) (v : S.v=![a,b,d,d]) (ap : 0 < a) (ab : a < b) (bd : b ≤ d)
    (wide : a+b < d) (gain : (a+b)/2+d < S.L) (ord : ∀ t,S.pos 2 t ≤ S.pos 3 t)
    (side : ∀ t, 6 ≤ t → S.pos 0 t < S.L/2) (triple : 7*a/2 < b)
    (six : 6*a < d) (hi : d ≤ 2*b) : False := by
  have bp := ap.trans ab
  have dp := bp.trans_le bd
  have va : S.v 0=a := by simp [v]
  have loose (t) (ht : 6 ≤ t) : S.pos 0 t ≤ S.L/2 := by
    exact (side t ht).le
  have off (T : ℝ) (late : 8 ≤ T) : S.pos 1 T≠0 := by
    intro hit
    obtain ⟨t,ht,zero⟩ := left_returns S h a b d v ap ab.le bd gain ord side T (by linarith)
    obtain ⟨s,hs,z,last⟩ := S.last_visit 1 0 T t ⟨T,⟨le_rfl,ht⟩,hit⟩
    have big := slow_dip S h a b d v ap ab.le bd s (by linarith [hs.1]) (by linarith) gain
    have high (u : ℝ) (near : |u-s| ≤ 1) : 0 < S.pos 0 u := by
      have mv := (abs_le.mp ((S.speed 0 u s).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg 0)))).1
      rw [va] at mv; linarith
    have long : s+1 < t := by
      by_contra! no
      linarith [high t (abs_le.mpr ⟨by linarith [hs.2],by linarith⟩)]
    obtain ⟨i,u,hu,e⟩ := h.visit_Ioc (x:=0) (T:=s+1) ⟨le_rfl,S.L_nonneg 0⟩ (by linarith [hs.1])
    have us : |u-s| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have away := fast_away S h a b d v ap ab.le bd wide gain loose s (late.trans hs.1) (by linarith) u us
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · linarith [high u us]
    · linarith [last u ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩ e,hu.1]
    · linarith
    · linarith [ord u]
  let R := (a+b)/(2*d)
  have time : d*R=(a+b)/2 := by dsimp [R]; field_simp
  have quarter : 1/4 < R := by nlinarith only [time,ap,hi,dp]
  have close : a*(2-R) < 7*a/4 := by nlinarith only [quarter,ap]
  apply low_left_impossible (S.shift 4) (h.shift (by norm_num)) a b d v ap ab bd wide gain (fun t => ord (t+4))
  intro u hu
  change S.pos 0 (u+4) ≤ b/2
  by_contra! high
  obtain ⟨t,ht,hit⟩ := left_returns S h a b d v ap ab.le bd gain ord side (u+4) (by linarith)
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' ht (S.continuous_pos 0).continuousOn
    (show 7*a/4∈Icc (S.pos 0 t) (S.pos 0 (u+4)) by constructor <;> linarith)
  have edge : S.pos 0 s+a*(3/2-R) < d/2 := by linarith
  obtain ⟨w,hw,zero⟩ := residual_left_endpoint S h a b d s v ap ab.le bd wide gain ord
    (by linarith [hs.1]) R time (by linarith) (Or.inl edge) (by linarith)
  exact off w (by linarith [hs.1,(abs_le.mp hw).1]) zero

theorem equal_leaders_optimal (a b d : ℝ) (an : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v=![a,b,d,d] ∧ S.L=L} ((a+b+2*d)/2) := by
  rcases le_or_gt d (a+b) with narrow | wide
  · exact equal_fast_window_greatest a b d an ab bd narrow
  rcases le_or_gt (2*b) (a+d) with high | hi
  · exact equal_leaders_greatest a b d an ab bd (Or.inr (Or.inr high))
  rcases le_or_gt (a^2+b^2) (4*a*b) with close | small
  · exact equal_leaders_all_ratios a b d an ab bd close
  rcases le_or_gt (borderExcess b d) a with paid | openGap
  · exact equal_leaders_greatest a b d an ab bd (Or.inl paid)
  have nn (i : Fin 4) : 0 ≤ (![a,b,d,d] : Fin 4 → ℝ) i := by fin_cases i <;> simp <;> linarith
  obtain ⟨P,pat,vel,len⟩ := partition_attains_nonnegative _ nn
  constructor
  · exact ⟨P,pat,vel,by rw [Fin.sum_univ_four] at len; change P.L=(a+b+d+d)/2 at len; linarith⟩
  rintro l ⟨S,h,v,rfl⟩
  by_contra! longer
  have gain : (a+b)/2+d < S.L := by linarith
  have ap : 0 < a := by
    by_contra! nonpos
    have cap := four_agents_of_zero_speed S h 0 (by simp [v]; linarith)
    rw [v,Fin.sum_univ_four] at cap; change S.L ≤ (a+b+d+d)/2 at cap; linarith
  have gap : a < b := by nlinarith only [small,ab,sq_nonneg a]
  have triple : 7*a/2 < b := by
    by_contra! no
    nlinarith only [small,mul_nonneg (sub_nonneg.mpr no) (sub_nonneg.mpr ab),sq_nonneg a,
      mul_nonneg ap.le (sub_nonneg.mpr no)]
  have six : 6*a < d := by
    have eq := (lt_div_iff₀ (by linarith : 0 < b+d)).mp openGap
    by_contra! no
    nlinarith only [eq,mul_le_mul_of_nonneg_right no (sub_nonneg.mpr ab),
      sq_nonneg (b-7*a/2),mul_pos ap (show 0 < b-7*a/2 by linarith),sq_nonneg a]
  let R := S.sort2 2 3 (by simp [v])
  have hp : Patrols R := h.sort2 (by decide) _
  have ordered (t) : R.pos 2 t ≤ R.pos 3 t := by simp [R,Schedule.sort2]
  have never := equal_leaders_no_midpoint R hp a b d v an ab bd gain
  rcases le_total (R.pos 0 6) (R.L/2) with left | right
  · apply barrier R hp a b d v ap gap bd wide gain ordered _ triple six (by linarith)
    intro t ht
    by_contra! bad
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc ht (R.continuous_pos 0).continuousOn
      (show R.L/2∈Icc (R.pos 0 6) (R.pos 0 t) from ⟨left,bad⟩)
    exact never w hw.1 eq
  · let σ := Equiv.swap (2:Fin 4) 3
    let Z := R.reflect.reindex σ
    have vz : Z.v=![a,b,d,d] := by funext i; change R.v (σ i)=_; rw [show R.v=![a,b,d,d] from v]; fin_cases i <;> rfl
    apply barrier Z (hp.reflect.reindex σ) a b d vz ap gap bd wide gain (fun t => sub_le_sub_left (ordered t) _) _ triple six (by linarith)
    intro t ht
    change R.L-R.pos 0 t < R.L/2
    by_contra! bad
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc' ht (R.continuous_pos 0).continuousOn
      (show R.L/2∈Icc (R.pos 0 t) (R.pos 0 6) from ⟨by linarith,right⟩)
    exact never w hw.1 eq

theorem equal_leaders_envelope (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    S.L ≤ (a+b+c+d)/2+(d-c)/2 := by
  let w : Fin 4 → ℝ := ![a,b,d,d]
  have larger (i) : S.v i ≤ w i := by rw [v]; fin_cases i <;> first | exact cd | exact le_rfl
  let T : Schedule 4 := { S with
    v := w
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (larger i) (abs_nonneg _)) }
  have nn : 0 ≤ a := by simpa [v] using S.v_nonneg 0
  have lim : S.L ≤ (a+b+2*d)/2 :=
    (equal_leaders_optimal a b d nn ab (bc.trans cd)).2 ⟨T,h,rfl,rfl⟩
  linarith

theorem four_agents_leader_gap (S : Schedule 4) (h : Patrols S) :
    ∃ i, ∀ j, j≠i → 2*S.L-(∑ k,S.v k) ≤ S.v i-S.v j := by
  let σ := Tuple.sort S.v
  let R := S.reindex σ
  have ord : Monotone R.v := Tuple.monotone_sort S.v
  have vel : R.v=![R.v 0,R.v 1,R.v 2,R.v 3] := by funext i; fin_cases i <;> rfl
  have bound := equal_leaders_envelope R (h.reindex σ) _ _ _ _ vel
    (ord (by decide)) (ord (by decide)) (ord (by decide))
  have total : (∑ i,R.v i)=∑ i,S.v i := Equiv.sum_comp σ S.v
  refine ⟨σ 3,?_⟩
  intro j ne
  obtain ⟨k,rfl⟩ := σ.surjective j
  have le : k ≤ 2 := by fin_cases k <;> first | decide | exact (ne rfl).elim
  rw [← total,Fin.sum_univ_four]
  change 2*R.L-_ ≤ R.v 3-R.v k
  linarith only [bound,ord le]

end Patrolling
