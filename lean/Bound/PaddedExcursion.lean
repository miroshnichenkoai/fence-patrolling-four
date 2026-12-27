import Bound.ProbeRosters

namespace Patrolling

open Set

private theorem centered_request (S : Schedule 4) (h : Patrols S) (x z : ℝ)
    (hx : x ∈ Icc 0 S.L) (hz : 1/2 ≤ z) :
    ∃ i t, |t-z| ≤ 1/2 ∧ S.pos i t=x := by
  obtain ⟨i,t,ht,hit⟩ := h x hx (z+1/2) (by linarith)
  exact ⟨i,t,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩,hit⟩

def PaddedExcursion (U a b c d R H J : ℝ) : Prop :=
  let X := 3/2-R
  let B := max (1/2) (1+H-J)
  let E := max 0 (max (2-H-R) (9/4-2*R))
  X*d ≤ 2*R*a ∨ U < J*d ∨ U < H*d+B*b ∨ U < (d+c)/2+B*b ∨ U < X*d+B*b+(1/2+E)*c

noncomputable def shortExcursionCost (a b c d R H J g : ℝ) : ℝ :=
  max (2*R*a) ((1-g)*d/2) + max (1/2) (1+H-J)*b +
    (1/2+max 0 (max (1-H-g/2) (2-2*R+g/2)))*c

set_option maxHeartbeats 800000 in
private theorem excursion_window_test (S : Schedule 4) (h : Patrols S) (a b c : Fin 4)
    (all : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=3) (N U R H J : ℝ) (n0 : 0≤N)
    (gain : U<S.L) (part : (∑ i,S.v i)/2<S.L) (r0 : 1 ≤ R) (r1 : R ≤ 5/4) (h0 : 1/2 ≤ H) (j0 : 1/2 ≤ J)
    (high : ∀ t : ℝ, ∃ s, t ≤ s ∧ R*S.v a < S.pos a s)
    (left : ∀ i t,N≤t → S.pos i t=0 → i=a ∨ i=3)
    (right : ∀ i t,N≤t → S.pos i t=S.L → i=b ∨ i=3)
    (thin : 2*R*S.v a < (3/2-R)*S.v 3) (far : J*S.v 3 ≤ U)
    (upper : H*S.v 3+max (1/2) (1+H-J)*S.v b ≤ U)
    (longCap : (S.v 3+S.v c)/2+max (1/2) (1+H-J)*S.v b ≤ U)
    (cost : ∀ g∈Icc (2*R-2) (1/2), shortExcursionCost (S.v a) (S.v b) (S.v c) (S.v 3) R H J g ≤ U) : False := by
  let B := max (1/2:ℝ) (1+H-J)
  have B0 : 1/2 ≤ B := le_max_left ..
  have B1 : 1+H-J ≤ B := le_max_right ..
  change H*S.v 3+B*S.v b ≤ U at upper
  change (S.v 3+S.v c)/2+B*S.v b ≤ U at longCap
  let X := 3/2-R
  let ε := (S.L-U)/4
  have ep : 0<ε := by dsimp [ε]; linarith
  let Z := min (X*S.v 3) (2*R*S.v a+ε)
  have zroom : 2*R*S.v a<Z := lt_min thin (by linarith)
  have zX : Z ≤ X*S.v 3 := min_le_left ..
  have zSlow : Z ≤ 2*R*S.v a+ε := min_le_right ..
  have z0 : 0 ≤ Z := (mul_nonneg (by linarith : 0 ≤ 2*R) (S.v_nonneg a)).trans zroom.le
  have capHalf : X*S.v 3 ≤ S.v 3/2 := by
    linarith only [mul_le_mul_of_nonneg_right (show X ≤ 1/2 by dsimp [X]; linarith) (S.v_nonneg 3)]
  have recurrent (t : ℝ) : ∃ s, t ≤ s ∧ S.pos a s=0 := by
    obtain ⟨i,s,late,hit,diff⟩ := twoAtEnd0_four S h part (max t N) 3
    have eq := (left i s ((le_max_right ..).trans late) hit).resolve_right diff
    exact ⟨s,(le_max_left ..).trans late,eq ▸ hit⟩
  obtain ⟨w,late,block⟩ := guard_block_of_reach S a R (2*Z) (by linarith) (by linarith only [zroom])
    high recurrent (N+J+2)
  have quiet (t : ℝ) (ht : t∈Icc (w-R) (w+R)) : S.pos a t≠0 ∧ S.pos a t≤Z :=
    ⟨(block t ht).1,by linarith only [(block t ht).2]⟩
  have own (T : ℝ) (lo : w-R+1 ≤ T) (hi : T ≤ w+R) :
      ∃ s∈Ico (T-1) T, S.pos 3 s=0 := by
    obtain ⟨i,s,hs,hit⟩ := h 0 ⟨le_rfl,S.L_nonneg 3⟩ T (by linarith)
    have inside : s∈Icc (w-R) (w+R) := ⟨by linarith [hs.1],hs.2.le.trans hi⟩
    have who := (left i s (by linarith [inside.1]) hit).resolve_left (fun eq => (quiet s inside).1 (eq ▸ hit))
    exact ⟨s,hs,who ▸ hit⟩
  obtain ⟨u,hu,atU⟩ := own (w-R+1) le_rfl (by linarith)
  obtain ⟨v,hv,atV⟩ := own (w+R) (by linarith) le_rfl
  obtain ⟨ul,ur⟩ := hu
  obtain ⟨vl,vr⟩ := hv
  have reach (t s q : ℝ) (hit : S.pos 3 s=0) (near : |t-s|≤q) : S.pos 3 t≤q*S.v 3 := by
    have mv := (le_abs_self _).trans ((S.speed 3 t s).trans (mul_le_mul_of_nonneg_left near (S.v_nonneg 3)))
    rw [hit,sub_zero] at mv; linarith only [mv]
  have pad (t q : ℝ) (qh : 1/2≤q) (lo : u-q ≤ t) (hi : t ≤ v+q) : S.pos 3 t≤q*S.v 3 := by
    by_cases first : t ≤ u+q
    · exact reach t u q atU (abs_le.mpr ⟨by linarith,by linarith⟩)
    by_cases last : v-q ≤ t
    · exact reach t v q atV (abs_le.mpr ⟨by linarith,by linarith⟩)
    obtain ⟨s,hs,hit⟩ := own (t+1/2) (by linarith) (by linarith)
    exact reach t s q hit (abs_le.mpr ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  have guarded (t : ℝ) (nt : w-R ≤ t) (lo : u-H ≤ t) (hi : t ≤ v+H) : S.L-B*S.v b ≤ S.pos b t := by
    let z := max (u-J+1/2) (min t (v+J-1/2))
    have zlo : u-J+1/2 ≤ z := le_max_left ..
    have zhi : z ≤ v+J-1/2 := max_le (by linarith) (min_le_right ..)
    have close : |z-t| ≤ B-1/2 := by
      dsimp [z]; rw [max_def,min_def]; split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
    obtain ⟨i,s,win,hit⟩ := centered_request S h S.L z ⟨S.L_nonneg 3,le_rfl⟩ (by linarith)
    have pos := pad s J j0 (by linarith [(abs_le.mp win).1]) (by linarith [(abs_le.mp win).2])
    have who := (right i s (by linarith [(abs_le.mp win).1]) hit).resolve_right (by rintro rfl; linarith)
    subst i
    have dt : |s-t| ≤ B := by linarith only [abs_sub_le s z t,win,close]
    have mv := (le_abs_self _).trans ((S.speed b s t).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg b)))
    rw [hit] at mv; linarith only [mv,mul_comm B (S.v b)]
  by_cases long : 1/2 ≤ v-u
  · let l := max (w-R) (u-1/2)
    let r := min (w+R) (v+1/2)
    have width : 3/2 ≤ r-l := by dsimp [l,r]; rw [max_def,min_def]; split_ifs <;> linarith
    have bound := one_agent_between_guards S h a b c 3 all (S.v 3/2) (B*S.v b) (S.v c) l r
      (by linarith [S.v_nonneg 3]) (mul_nonneg (by linarith) (S.v_nonneg b)) le_rfl (by dsimp [l]; linarith [le_max_left (w-R) (u-1/2)])
      (by linarith) (by
        intro t ht
        obtain ⟨t0,tu⟩ := max_le_iff.mp ht.1
        obtain ⟨t1,tv⟩ := le_min_iff.mp ht.2
        refine ⟨(quiet t ⟨t0,t1⟩).2.trans (zX.trans capHalf),guarded t t0 (by linarith) (by linarith),?_⟩
        linarith only [pad t (1/2) le_rfl tu tv])
    rw [max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_right width (S.v_nonneg c)])] at bound
    linarith only [bound,longCap,gain]
  let g := v-u
  have g0 : 2*R-2 ≤ g := by dsimp [g]; linarith
  have g1 : g ≤ 1/2 := le_of_not_ge long
  let E := max (0:ℝ) (max (1-H-g/2) (2-2*R+g/2))
  have E0 : 0 ≤ E := le_max_left ..
  have E1 : 1-H-g/2 ≤ E := (le_max_left ..).trans (le_max_right ..)
  have E2 : 2-2*R+g/2 ≤ E := (le_max_right ..).trans (le_max_right ..)
  let K := max Z ((1-g)*S.v 3/2)
  let x := K+ε
  let y := S.L-B*S.v b-ε
  have zK : Z ≤ K := le_max_left ..
  have fK : (1-g)*S.v 3/2 ≤ K := le_max_right ..
  have estimate := cost g ⟨g0,g1⟩
  change max (2*R*S.v a) ((1-g)*S.v 3/2)+B*S.v b+(1/2+E)*S.v c ≤ U at estimate
  have Kcap : K ≤ max (2*R*S.v a) ((1-g)*S.v 3/2)+ε := by
    exact max_le (by linarith only [zSlow,le_max_left (2*R*S.v a) ((1-g)*S.v 3/2)])
      (by linarith only [ep,le_max_right (2*R*S.v a) ((1-g)*S.v 3/2)])
  have gap : (1/2+E)*S.v c < y-x := by dsimp only [x,y,ε] at *; linarith only [estimate,Kcap,gain]
  have xy : x<y := by linarith only [gap,mul_nonneg (by linarith : 0≤1/2+E) (S.v_nonneg c)]
  have x0 : 0≤x := by dsimp only [x]; linarith only [ep,z0,zK]
  have yL : y≤S.L := by dsimp [y]; linarith [mul_nonneg (show 0≤B by linarith) (S.v_nonneg b)]
  obtain ⟨i,s,window,hit⟩ := centered_request S h x ((u+v)/2) ⟨x0,xy.le.trans yL⟩ (by linarith)
  obtain ⟨slo,shi⟩ := abs_le.mp window
  have sq : s∈Icc (w-R) (w+R) := ⟨by linarith,by linarith⟩
  have slow := (quiet s sq).2
  have rightS := guarded s sq.1 (by linarith) (by linarith)
  have fast : S.pos 3 s ≤ K := by
    apply le_trans _ fK
    rw [show (1-g)*S.v 3/2=((1-g)/2)*S.v 3 by ring]
    by_cases first : s ≤ (u+v)/2
    · apply reach s u _ atU; apply abs_le.mpr; dsimp [g]; constructor <;> linarith
    · apply reach s v _ atV; apply abs_le.mpr; dsimp [g]; constructor <;> linarith
  have onlyC : i=c := by
    rcases all i with rfl | rfl | eq | rfl
    · dsimp [x] at hit; linarith
    · dsimp [y] at xy; linarith
    · exact eq
    · dsimp [x] at hit; linarith
  subst i
  let l := max (w-R) (u-H)
  let r := min (w+R) (v+H)
  have span : 1 ≤ r-l := by dsimp [r,l]; rw [max_def,min_def]; split_ifs <;> linarith
  have early : l+1/2 ≤ s+E := by dsimp only [g] at E1 E2; dsimp [l]; rw [max_def]; split_ifs <;> linarith
  have later : s-E ≤ r-1/2 := by dsimp only [g] at E1 E2; dsimp [r]; rw [min_def]; split_ifs <;> linarith
  let z := max (l+1/2) (min s (r-1/2))
  have zlo : l+1/2 ≤ z := le_max_left ..
  have zhi : z ≤ r-1/2 := max_le (by linarith) (min_le_right ..)
  have zs : |z-s| ≤ E := by dsimp [z]; rw [max_def,min_def]; split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have wl : w-R ≤ l := le_max_left ..
  obtain ⟨j,t,win,hitY⟩ := centered_request S h y z ⟨x0.trans xy.le,yL⟩ (by linarith)
  obtain ⟨tlo,thi⟩ := abs_le.mp win
  have tl : l ≤ t := by linarith
  have tr : t ≤ r := by linarith
  obtain ⟨tw,tu⟩ := max_le_iff.mp tl
  obtain ⟨te,tv⟩ := le_min_iff.mp tr
  have onlyC : j=c := by
    have low := (quiet t ⟨tw,te⟩).2
    have high := guarded t tw tu tv
    have fc := pad t H h0 tu tv
    rcases all j with rfl | rfl | eq | rfl
    · dsimp [x] at xy; linarith
    · dsimp [y] at hitY; linarith
    · exact eq
    · dsimp [y,ε] at hitY; linarith
  subst j
  have dt := (abs_sub_le t z s).trans (add_le_add win zs)
  have mv := (le_abs_self _).trans ((S.speed c t s).trans (mul_le_mul_of_nonneg_left dt (S.v_nonneg c)))
  rw [hitY,hit] at mv; linarith only [gap,mv]

theorem padded_excursion_of_reach (S : Schedule 4) (h : Patrols S) (a b c : Fin 4)
    (all : ∀ i, i=a ∨ i=b ∨ i=c ∨ i=3) (N U R H J : ℝ) (n0 : 0≤N)
    (gain : U<S.L) (part : (∑ i,S.v i)/2<S.L) (r0 : 1 ≤ R) (r1 : R ≤ 5/4) (h0 : 1/2 ≤ H) (j0 : 1/2 ≤ J)
    (high : ∀ t : ℝ, ∃ s, t ≤ s ∧ R*S.v a < S.pos a s)
    (left : ∀ i t,N≤t → S.pos i t=0 → i=a ∨ i=3)
    (right : ∀ i t,N≤t → S.pos i t=S.L → i=b ∨ i=3) :
    PaddedExcursion U (S.v a) (S.v b) (S.v c) (S.v 3) R H J := by
  by_contra! no
  simp only [PaddedExcursion,not_or,not_le,not_lt] at no
  obtain ⟨thin,far,upper,longCap,travel⟩ := no
  apply excursion_window_test S h a b c all N U R H J n0 gain part r0 r1 h0 j0 high left right thin far upper longCap
  intro g wg
  have initial : max (2*R*S.v a) ((1-g)*S.v 3/2) ≤ (3/2-R)*S.v 3 := max_le thin.le (by
    nlinarith only [mul_nonneg (S.v_nonneg 3) (sub_nonneg.mpr wg.1)])
  let E := max (0:ℝ) (max (2-H-R) (9/4-2*R))
  have one : 2-H-R ≤ E := (le_max_left ..).trans (le_max_right ..)
  have two : 9/4-2*R ≤ E := (le_max_right ..).trans (le_max_right ..)
  have step : max 0 (max (1-H-g/2) (2-2*R+g/2)) ≤ E := max_le (le_max_left ..)
    (max_le (by linarith [wg.1]) (by linarith [wg.2]))
  unfold shortExcursionCost
  change (3/2-R)*S.v 3+max (1/2) (1+H-J)*S.v b+(1/2+E)*S.v c ≤ U at travel
  linarith only [travel,initial,mul_le_mul_of_nonneg_right step (S.v_nonneg c)]

end Patrolling
