import Bound.SharedGuardPassage
import Bound.ObservedBorder
import Bound.ThreeFiniteArrival
import Bound.GuardSeparation

namespace Patrolling

open Set

theorem local_guard_reach (S : Schedule 4) (h : Patrols S) (a f : Fin 4)
    (af : S.v a ≤ S.v f) (fp : 0 < S.v f)
    (x s w R : ℝ) (late : 1 ≤ s) (high : atlasHarmonic (S.v a) (S.v f) < x)
    (left : ∀ i t, |s-t| ≤ S.v f/(S.v a+S.v f) → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (atX : S.pos a s=x) (half : 1/2 ≤ R) (near : |w-s| ≤ R) :
    S.pos f w ≤ x+S.v f*R := by
  let r := S.v f/(S.v a+S.v f)
  have dp := add_pos_of_nonneg_of_pos (S.v_nonneg a) fp
  have large : 1/2 ≤ r := (le_div_iff₀ dp).mpr (by linarith)
  have small : r ≤ 1 := (div_le_iff₀ dp).mpr (by linarith [S.v_nonneg a])
  have low : S.v a*r < x := by unfold r; rwa [← mul_div_assoc]
  have pay : S.v f*(1-r) < x := by
    have eq : S.v f*(1-r)=S.v a*r := by dsimp [r]; field_simp; ring
    rwa [eq]
  let z := max (s-r+1/2) (w-R-1/2+r)
  have zs : |z-s| ≤ r-1/2 ∧ |z-w| ≤ R+1/2-r := by
    obtain ⟨l,u⟩ := abs_le.mp near
    dsimp [z]; rw [max_def]; split <;> simp only [abs_le] <;> constructor <;> constructor <;> linarith
  obtain ⟨i,t,ht,zero⟩ := h 0 ⟨le_rfl,S.L_nonneg f⟩ (z+1/2) (by linarith [(abs_le.mp zs.1).1])
  have tz : |t-z| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have st : |s-t| ≤ r := by linarith only [abs_sub_le t z s,abs_sub_comm t s,tz,zs.1]
  have wt : |w-t| ≤ R+1-r := by linarith only [abs_sub_le t z w,abs_sub_comm t w,tz,zs.2]
  rcases left i t st zero with guard | shared
  · have m := (abs_le.mp ((S.speed a s t).trans (mul_le_mul_of_nonneg_left st (S.v_nonneg a)))).2
    linarith only [atX,guard,m,low]
  · have m := (abs_le.mp ((S.speed f w t).trans (mul_le_mul_of_nonneg_left wt fp.le))).2
    linarith only [shared,m,pay]

theorem harmonic_guard_reach (S : Schedule 4) (h : Patrols S) (a f : Fin 4)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (af : S.v a ≤ S.v f) (fp : 0 < S.v f)
    (x s w R : ℝ) (late : N+1 ≤ s) (high : atlasHarmonic (S.v a) (S.v f) < x)
    (atX : S.pos a s=x) (half : 1/2 ≤ R) (near : |w-s| ≤ R) :
    S.pos f w ≤ x+S.v f*R := by
  apply local_guard_reach S h a f af fp x s w R (by linarith) high _ atX half near
  intro i t st
  have sm : S.v f/(S.v a+S.v f) ≤ 1 :=
    (div_le_iff₀ (add_pos_of_nonneg_of_pos (S.v_nonneg a) fp)).mpr (by linarith [S.v_nonneg a])
  exact left i t (by linarith [(abs_le.mp st).2])

theorem left_team_reach (S : Schedule 4) (h : Patrols S) (a f : Fin 4)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (af : S.v a ≤ S.v f) (fp : 0 < S.v f)
    (x s w R : ℝ) (late : N+1 ≤ s) (high : atlasHarmonic (S.v a) (S.v f) < x)
    (atX : S.pos a s=x ∨ S.pos f s=x) (half : 1/2 ≤ R) (near : |w-s| ≤ R) :
    S.pos f w ≤ x+S.v f*R := by
  rcases atX with guard | shared
  · exact harmonic_guard_reach S h a f N nn left af fp x s w R late high guard half near
  · have m := (abs_le.mp ((S.speed f w s).trans (mul_le_mul_of_nonneg_left near fp.le))).2
    linarith only [m,shared]

theorem joint_transfer_bound (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (comp : ({a,c,f} : Finset (Fin 4))ᶜ={b})
    (N W : ℝ) (nn : 0 ≤ N) (cap : ∀ i,S.v i ≤ W) (order : S.v c ≤ S.v f)
    (K x : ℝ) (price : max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f)) ≤ K)
    (confined : ∀ w, N+3 ≤ w → S.pos a w ≤ x+K)
    (s t : ℝ) (late : N+5 ≤ s) (near : |s-t| ≤ 1)
    (reach : ∀ w R, 1/2 ≤ R → |w-s| ≤ R → S.pos f w ≤ x+S.v f*R)
    (middle : ∀ w R, 1/2 ≤ R → |w-t| ≤ R → S.pos c w ≤ x+S.v c*R)
    (xn : 0 ≤ x) : S.L ≤ x+K+atlasHarmonic (S.v b) W := by
  obtain ⟨r,rs,_,one,two⟩ := pair_visit_center (S.v_nonneg f) (S.v_nonneg c) near
  have eq : max (max (S.v f) (S.v c)/2) (2*S.v f*S.v c/(S.v f+S.v c))=max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f)) := by
    rw [max_eq_left order,add_comm (S.v f) (S.v c)]
    unfold atlasHarmonic; congr 1; ring
  rw [eq] at one two
  have rl : N+4 ≤ r := by linarith [(abs_le.mp rs).1]
  have bound : ∀ i∈({a,c,f} : Finset (Fin 4)), S.wmax i (r+1/2) ≤ x+K := by
    intro i hi
    obtain ⟨⟨w,hw,atW⟩,_⟩ := S.wmax_spec i (r+1/2)
    have wr : |w-r| ≤ 1/2 := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    rcases (show i=a ∨ i=c ∨ i=f by simpa using hi) with rfl | rfl | rfl
    · rw [← atW]; exact confined w (by linarith [hw.1])
    · rw [← atW]
      have control := middle w (1/2+|r-t|) (by linarith [abs_nonneg (r-t)])
        (by linarith only [wr,abs_sub_le w r t])
      linarith only [control,two,price]
    · rw [← atW]
      have control := reach w (1/2+|r-s|) (by linarith [abs_nonneg (r-s)])
        (by linarith only [wr,abs_sub_le w r s])
      linarith only [control,one,price]
  have res := observed_window_border S h W cap {a,c,f} r (x+K)
    (by linarith [S.v_nonneg f,show S.v f/2 ≤ K from (le_max_left ..).trans price])
    (by rw [comp]; norm_num; linarith) bound
  rw [comp,Finset.sum_singleton] at res
  exact res

theorem transfer_bound (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (comp : ({a,c,f} : Finset (Fin 4))ᶜ={b})
    (N W : ℝ) (nn : 0 ≤ N) (cap : ∀ i,S.v i ≤ W) (order : S.v c ≤ S.v f)
    (K x : ℝ) (price : max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f)) ≤ K)
    (confined : ∀ w, N+3 ≤ w → S.pos a w ≤ x+K)
    (s t : ℝ) (late : N+5 ≤ s) (near : |s-t| ≤ 1)
    (reach : ∀ w R, 1/2 ≤ R → |w-s| ≤ R → S.pos f w ≤ x+S.v f*R)
    (middle : S.pos c t=x) : S.L ≤ x+K+atlasHarmonic (S.v b) W := by
  apply joint_transfer_bound S h a b c f comp N W nn cap order K x price confined s t late near reach
  · intro w R _ wt
    have := (le_abs_self _).trans ((S.speed c w t).trans (mul_le_mul_of_nonneg_left wt (S.v_nonneg c)))
    linarith
  exact middle ▸ (S.inside c t).1

theorem harmonic_change (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (comp : ({a,c,f} : Finset (Fin 4))ᶜ={b})
    (N : ℝ) (nn : 0 ≤ N) (cap : ∀ i,S.v i ≤ S.v f) (fp : 0 < S.v f)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (K x : ℝ) (price : max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f)) ≤ K)
    (high : atlasHarmonic (S.v a) (S.v f) < x)
    (confined : ∀ w, N+3 ≤ w → S.pos a w ≤ x+K)
    (s t : ℝ) (late : N+5 ≤ s) (near : |s-t| ≤ 1)
    (atX : S.pos a s=x ∨ S.pos f s=x) (middle : S.pos c t=x) :
    S.L ≤ x+K+atlasHarmonic (S.v b) (S.v f) := by
  apply transfer_bound S h a b c f comp N _ nn cap (cap c) K x price confined s t late near _ middle
  exact fun w R => left_team_reach S h a f N nn left (cap a) fp x s w R (by linarith) high atX

theorem harmonic_team_strip (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (all : ∀ i,i=a ∨ i=b ∨ i=c ∨ i=f) (comp : ({a,c,f} : Finset (Fin 4))ᶜ={b})
    (cf : c≠f) (cap : ∀ i,S.v i ≤ S.v f) (fp : 0 < S.v f)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (K x : ℝ) (price : max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f)) ≤ K)
    (high : atlasHarmonic (S.v a) (S.v f) < x)
    (pay : x+K+atlasHarmonic (S.v b) (S.v f) < S.L)
    (confined : ∀ w, N+3 ≤ w → S.pos a w ≤ x+K)
    (outside : ∀ w, N+3 ≤ w → x < S.pos b w)
    (u w : ℝ) (late : N+5 ≤ u) (uw : u ≤ w) (z : S.pos f u=0) :
    S.pos f w ≤ x+S.v f/2 := by
  by_contra! extra
  have xn : 0 ≤ x := (div_nonneg (mul_nonneg (S.v_nonneg a) fp.le)
    (add_nonneg (S.v_nonneg a) fp.le)).trans high.le
  have hx : x∈Icc 0 S.L := ⟨xn,by linarith [(S.inside f w).2]⟩
  obtain ⟨p,hp,atP⟩ := intermediate_value_Icc uw (S.continuous_pos f).continuousOn
    (show x∈Icc (S.pos f u) (S.pos f w) from ⟨by linarith,by linarith⟩)
  have span : p+1/2 < w := by
    have mv := (le_abs_self _).trans (S.speed f w p)
    rw [atP,abs_of_nonneg (sub_nonneg.mpr hp.2)] at mv
    apply (mul_lt_mul_iff_right₀ fp).mp; linarith
  obtain ⟨i,r,hr,hit⟩ := h x hx (w+1/2) (by linarith [hp.1])
  have pr : p ≤ r := by linarith [hr.1]
  have middle : S.pos c r=x := by
    have close : |w-r| ≤ 1/2 := abs_le.mpr ⟨by linarith [hr.2],by linarith [hr.1]⟩
    have exclude (z : S.pos a r=x ∨ S.pos f r=x) : False := by
      have reach := left_team_reach S h a f N nn left (cap a) fp x r w (1/2)
        (by linarith [hp.1]) high z le_rfl close
      linarith
    rcases all i with rfl | rfl | rfl | rfl
    · exact (exclude (Or.inl hit)).elim
    · exact ((outside r (by linarith [hp.1])).ne' hit).elim
    · exact hit
    · exact (exclude (Or.inr hit)).elim
  obtain ⟨j,s,t,ne,ps,st,short,_,atS,atT,_⟩ := finite_arrival_between S (h.through r).closed
    x hx c f cf.symm p r (by linarith [hp.1]) pr le_rfl atP middle
  have sl : N+5 ≤ s := late.trans (hp.1.trans ps)
  have atX : S.pos a s=x ∨ S.pos f s=x := by
    rcases all j with rfl | rfl | rfl | rfl
    · exact Or.inl atS
    · exact ((outside s (by linarith)).ne' atS).elim
    · exact (ne rfl).elim
    · exact Or.inr atS
  have H := harmonic_change S h a b c f comp N nn cap fp left K x price high confined s t sl
    (abs_le.mpr ⟨by linarith,by linarith⟩) atX atT
  linarith

theorem harmonic_roster_bound (S : Schedule 4) (h : Patrols S) (a b c f : Fin 4)
    (all : ∀ i,i=a ∨ i=b ∨ i=c ∨ i=f) (comp : ({a,c,f} : Finset (Fin 4))ᶜ={b})
    (cf : c≠f) (cap : ∀ i,S.v i ≤ S.v f) (fp : 0 < S.v f)
    (N : ℝ) (nn : 0 ≤ N)
    (left : ∀ i t, N ≤ t → S.pos i t=0 → S.pos a t=0 ∨ S.pos f t=0)
    (right : ∀ i t, N ≤ t → S.pos i t=S.L → S.pos b t=S.L ∨ S.pos f t=S.L)
    (gain : (∑ i,S.v i)/2 < S.L) (K : ℝ)
    (price : K=max (S.v f/2) (2*atlasHarmonic (S.v c) (S.v f))) :
    S.L ≤ max (atlasHarmonic (S.v a) (S.v f)) (11/4*S.v a-K) +
      max (K+atlasHarmonic (S.v b) (S.v f)) (11/4*S.v b) := by
  by_contra! better
  have large : S.v f/2 ≤ K := by rw [price]; exact le_max_left ..
  have H (i) : 0 ≤ atlasHarmonic (S.v i) (S.v f) :=
    div_nonneg (mul_nonneg (S.v_nonneg i) fp.le) (add_nonneg (S.v_nonneg i) fp.le)
  obtain ⟨x,lo,hi⟩ := exists_between (lt_sub_iff_add_lt.mpr better)
  have high := (le_max_left ..).trans_lt lo
  have thin := (le_max_right ..).trans_lt lo
  have pay := (le_max_left ..).trans_lt (lt_sub_comm.mp hi)
  have room := (le_max_right ..).trans_lt (lt_sub_comm.mp hi)
  have xn := (H a).trans high.le
  have wide : x+S.v f/2 < S.L := by linarith [H b]
  have far : S.v f/2 < S.L := by linarith
  have reflL (i u) (hu : N ≤ u) (eq : S.reflect.pos i u=0) :
      S.reflect.pos b u=0 ∨ S.reflect.pos f u=0 := by
    change S.L-S.pos i u=0 at eq
    change S.L-S.pos b u=0 ∨ S.L-S.pos f u=0
    rcases right i u hu (by linarith) with z | z <;> [left;right] <;> linarith
  have reflR (i u) (hu : N ≤ u) (eq : S.reflect.pos i u=S.reflect.L) :
      S.reflect.pos a u=S.reflect.L ∨ S.reflect.pos f u=S.reflect.L := by
    change S.L-S.pos i u=S.L at eq
    change S.L-S.pos a u=S.L ∨ S.L-S.pos f u=S.L
    rcases left i u hu (by linarith) with z | z <;> [left;right] <;> linarith
  have confined (w : ℝ) (hw : N+3 ≤ w) : S.pos a w ≤ x+K := by
    have lim := shared_guard_clearance S.reflect h.reflect b a f N nn reflL reflR gain far w (by linarith)
    change S.L-11/4*S.v a ≤ S.L-S.pos a w at lim
    linarith
  have outside (w : ℝ) (hw : N+3 ≤ w) : x < S.pos b w := by
    linarith [shared_guard_clearance S h a b f N nn left right gain far w (by linarith)]
  have full (T : ℝ) : ∃ t, T ≤ t ∧ S.pos f t=S.L := by
    obtain ⟨w,hw,eq⟩ := shared_at_zero S.reflect h.reflect f b N gain
      (fun i t ht z => (reflL i t ht z).symm) T
    change S.L-S.pos f w=0 at eq
    exact ⟨w,hw,by linarith⟩
  have zero := shared_at_zero S h f a N gain (fun i t ht z => (left i t ht z).symm)
  obtain ⟨u,late,z⟩ := zero (N+5)
  obtain ⟨w,uw,e⟩ := full u
  have lim := harmonic_team_strip S h a b c f all comp cf cap fp N nn left K x price.ge high
    (by linarith) confined outside u w late uw z
  linarith

end Patrolling
