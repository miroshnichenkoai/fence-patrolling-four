import Bound.TeamCut

namespace Patrolling

noncomputable def handoffReach (u v : ℝ) : ℝ := max (max u v / 2) (2*atlasHarmonic u v)

noncomputable def oppositeHandoffCost (u v m f : ℝ) : ℝ :=
  handoffReach u v + max (max u v) (f/2 + max (max u v) m/2)

noncomputable def shiftedHandoffCost (u v m f q : ℝ) : ℝ :=
  let C := max u v
  handoffReach u v + max ((1/2+q)*C) (f/2+max (q*C) ((1-q)*m))

private theorem centered_request (S : Schedule 4) (h : Patrols S) (x t : ℝ)
    (inside : x∈Set.Icc 0 S.L) (late : 1/2 ≤ t) :
    ∃ i u, |u-t| ≤ 1/2 ∧ S.pos i u=x := by
  obtain ⟨i,u,win,hit⟩ := h x inside (t+1/2) (by linarith)
  exact ⟨i,u,abs_le.mpr ⟨by linarith [win.1],by linarith [win.2]⟩,hit⟩

theorem handoff_position_bound {k : ℕ} (S : Schedule k) (i : Fin k) (u r z K R : ℝ)
    (hit : S.pos i u=0) (paid : S.v i*(1/2+|r-u|) ≤ K) (near : |z-r| ≤ 1/2+R) :
    S.pos i z ≤ K+R*S.v i := by
  have mv := (le_abs_self (S.pos i z-S.pos i u)).trans (S.speed i z u)
  rw [hit,sub_zero] at mv
  have time := (abs_sub_le z r u).trans (add_le_add near le_rfl)
  linarith only [mv,paid,mul_le_mul_of_nonneg_left time (S.v_nonneg i)]

theorem shifted_handoff_bound_at_center (S : Schedule 4) (h : Patrols S) (i j m f : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=f) (s t r K q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1/2) (lateR : 3 ≤ r)
    (zi : S.pos i s=0) (zj : S.pos j t=0)
    (pi : S.v i*(1/2+|r-s|) ≤ K) (pj : S.v j*(1/2+|r-t|) ≤ K)
    (off : ∀ z ∈ Set.Ico (r-(1+q)) (r+(1+q)), S.pos m z ≠ S.L) :
    S.L ≤ K + max ((1/2+q)*max (S.v i) (S.v j)) (S.v f/2+max (q*max (S.v i) (S.v j)) ((1-q)*S.v m)) := by
  let C := max (S.v i) (S.v j)
  let D := max (q*C) ((1-q)*S.v m)
  let H := max ((1/2+q)*C) (S.v f/2+D)
  have ik : S.v i ≤ C := le_max_left ..
  have jk : S.v j ≤ C := le_max_right ..
  have cd : q*C ≤ D := le_max_left ..
  have md : (1-q)*S.v m ≤ D := le_max_right ..
  have cH : (1/2+q)*C ≤ H := le_max_left ..
  have dH : S.v f/2+D ≤ H := le_max_right ..
  have d0 : 0 ≤ D := (mul_nonneg q0 ((S.v_nonneg i).trans ik)).trans cd
  have k0 : 0 ≤ K := (mul_nonneg (S.v_nonneg i) (by linarith [abs_nonneg (r-s)])).trans pi
  by_contra! better
  change K+H < S.L at better
  let ε := (S.L-K-H)/4
  let x := K+ε
  let y := S.L-S.v f/2-ε
  have ep : 0 < ε := by dsimp [ε]; linarith
  have x0 : 0 ≤ x := by dsimp [x]; linarith
  have xy : x+D < y := by dsimp [x,y,ε]; linarith only [better,dH]
  have xlt : x<y := by linarith only [xy,d0]
  have yL : y ≤ S.L := by dsimp [y]; linarith [S.v_nonneg f]
  have pin (z : ℝ) (near : |z-r| ≤ 1/2+q) : S.L-S.v f/2 ≤ S.pos f z := by
    obtain ⟨k,u,win,hit⟩ := h S.L ⟨S.L_nonneg i,le_rfl⟩ (z+1/2) (by linarith [(abs_le.mp near).1])
    have uz : |u-z| ≤ 1/2 := abs_le.mpr ⟨by linarith [win.1],by linarith [win.2]⟩
    have reach : |u-r| ≤ 1/2+(1/2+q) := (abs_sub_le u z r).trans (add_le_add uz near)
    rcases all k with eq | eq | eq | eq <;> subst k
    · have p := handoff_position_bound S _ s r u K (1/2+q) zi pi reach; rw [hit] at p
      linarith only [p,better,cH,mul_le_mul_of_nonneg_left ik (show 0 ≤ 1/2+q by linarith)]
    · have p := handoff_position_bound S _ t r u K (1/2+q) zj pj reach; rw [hit] at p
      linarith only [p,better,cH,mul_le_mul_of_nonneg_left jk (show 0 ≤ 1/2+q by linarith)]
    · exact (off u ⟨by linarith [win.1,(abs_le.mp near).1], by linarith [win.2,(abs_le.mp near).2]⟩ hit).elim
    · have mv := (le_abs_self (S.pos f u-S.pos f z)).trans (S.speed f u z)
      rw [hit] at mv; linarith only [mv,mul_le_mul_of_nonneg_left uz (S.v_nonneg f)]
  obtain ⟨k,u,ur,hit⟩ := centered_request S h x r ⟨x0,xlt.le.trans yL⟩ (by linarith)
  have first : S.pos m u=x := by
    rcases all k with eq | eq | eq | eq <;> subst k
    · have p := handoff_position_bound S _ s r u K 0 zi pi (by linarith); rw [hit] at p; dsimp [x] at p; linarith
    · have p := handoff_position_bound S _ t r u K 0 zj pj (by linarith); rw [hit] at p; dsimp [x] at p; linarith
    · exact hit
    · have p := pin u (by linarith); rw [hit] at p; dsimp [y] at xlt; linarith
  let w := r+(2*q)*(u-r)
  have wnear : |w-r| ≤ q := calc
    |w-r| = (2*q)*|u-r| := by rw [show w-r=(2*q)*(u-r) by dsimp [w]; ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*q)]
    _ ≤ q := by linarith only [mul_le_mul_of_nonneg_left ur (show 0 ≤ 2*q by positivity)]
  have wtime : |w-u| ≤ 1/2-q := calc
    |w-u| = (1-2*q)*|u-r| := by
      rw [show w-u=(1-2*q)*(r-u) by dsimp [w]; ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-2*q),abs_sub_comm r u]
    _ ≤ 1/2-q := by linarith only [mul_le_mul_of_nonneg_left ur (show 0 ≤ 1-2*q by linarith)]
  obtain ⟨k,v,vw,last⟩ := centered_request S h y w ⟨x0.trans xlt.le,yL⟩ (by linarith [(abs_le.mp wnear).1])
  have vr : |v-r| ≤ 1/2+q := (abs_sub_le v w r).trans (add_le_add vw wnear)
  have vu : |v-u| ≤ 1-q := (abs_sub_le v w u).trans (by linarith only [vw,wtime])
  rcases all k with eq | eq | eq | eq <;> subst k
  · have p := handoff_position_bound S _ s r v K q zi pi vr; rw [last] at p
    dsimp [x] at xy; linarith only [xy,ep,p,mul_le_mul_of_nonneg_left ik q0,cd]
  · have p := handoff_position_bound S _ t r v K q zj pj vr; rw [last] at p
    dsimp [x] at xy; linarith only [xy,ep,p,mul_le_mul_of_nonneg_left jk q0,cd]
  · have mv := (le_abs_self (S.pos m v-S.pos m u)).trans (S.speed m v u)
    rw [first,last] at mv; linarith only [xy,mv,md,mul_le_mul_of_nonneg_left vu (S.v_nonneg m)]
  · have p := pin v vr; rw [last] at p; dsimp [y] at p; linarith

theorem shifted_handoff_bound (S : Schedule 4) (h : Patrols S) (i j m f : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=f) (s t q : ℝ) (q0 : 0 ≤ q) (q1 : q ≤ 1/2) (late : 4 ≤ s) (close : |s-t| ≤ 1)
    (zi : S.pos i s=0) (zj : S.pos j t=0)
    (off : ∀ z, |z-s| ≤ 5/2 → S.pos m z ≠ S.L) :
    S.L ≤ shiftedHandoffCost (S.v i) (S.v j) (S.v m) (S.v f) q := by
  obtain ⟨r,rs,_,pi,pj⟩ := pair_visit_center (S.v_nonneg i) (S.v_nonneg j) close
  have eq : 2*S.v i*S.v j/(S.v i+S.v j) = 2*atlasHarmonic (S.v i) (S.v j) := by unfold atlasHarmonic; ring
  rw [eq] at pi pj
  apply shifted_handoff_bound_at_center S h i j m f all s t r _ q q0 q1 (by linarith [(abs_le.mp rs).1]) zi zj pi pj
  intro z hz
  apply off
  have zr : |z-r| ≤ 1+q := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  exact (abs_sub_le z r s).trans (by linarith only [zr,rs,q1])

theorem opposite_absence_handoff_bound (S : Schedule 4) (h : Patrols S) (i j m f : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=f) (s t : ℝ) (late : 4 ≤ s) (close : |s-t| ≤ 1)
    (zi : S.pos i s=0) (zj : S.pos j t=0)
    (off : ∀ z, |z-s| ≤ 5/2 → S.pos m z ≠ S.L) :
    S.L ≤ oppositeHandoffCost (S.v i) (S.v j) (S.v m) (S.v f) := by
  have cap := shifted_handoff_bound S h i j m f all s t (1/2) (by norm_num) le_rfl late close zi zj off
  unfold shiftedHandoffCost at cap; unfold oppositeHandoffCost
  norm_num at cap ⊢
  simpa only [show max (1/2*max (S.v i) (S.v j)) (1/2*S.v m)=max (max (S.v i) (S.v j)) (S.v m)/2 by
    rcases le_total (max (S.v i) (S.v j)) (S.v m) with le | le
    · rw [max_eq_right le,max_eq_right (by linarith)]; ring
    · rw [max_eq_left le,max_eq_left (by linarith)]; ring] using cap

theorem handoff_reach_mean (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    handoffReach u v ≤ (u+v)/2 := by
  apply max_le
  · rcases le_total u v with uv | vu
    · rw [max_eq_right uv]; linarith
    · rw [max_eq_left vu]; linarith
  · linarith only [atlas_harmonic_tangent u v (1/2) hu hv]

theorem handoff_forces_opposite (S : Schedule 4) (h : Patrols S) (i j m f : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=f) (total : (∑ k,S.v k)=S.v i+S.v j+S.v m+S.v f)
    (fast : max (S.v i) (S.v j) ≤ S.v m) (room : 2*max (S.v i) (S.v j) ≤ S.v m+S.v f)
    (gain : (∑ k,S.v k)/2 < S.L) (s t : ℝ) (late : 4 ≤ s) (close : |s-t| ≤ 1)
    (zi : S.pos i s=0) (zj : S.pos j t=0) :
    ∃ z, |z-s| ≤ 5/2 ∧ S.pos m z=S.L := by
  by_contra! no
  have cap := opposite_absence_handoff_bound S h i j m f all s t late close zi zj no
  unfold oppositeHandoffCost at cap
  rw [max_eq_right fast,max_eq_right (by linarith : max (S.v i) (S.v j) ≤ S.v f/2+S.v m/2)] at cap
  rw [total] at gain
  linarith only [gain,cap,handoff_reach_mean _ _ (S.v_nonneg i) (S.v_nonneg j)]

private theorem sum_for_handoff (v : Fin 4 → ℝ) (i j f : Fin 4) (ij : i≠j) (im : i≠3) (jm : j≠3)
    (fi : f≠i) (fj : f≠j) (fm : f≠3) (all : ∀ k, k=i ∨ k=j ∨ k=3 ∨ k=f) :
    (∑ k,v k) = v i+v j+v 3+v f := by
  have univ : ({i,j,3,f} : Finset (Fin 4))=Finset.univ := by ext k; simp [all k]
  rw [←univ]
  simp [ij,im,jm,Ne.symm fi,Ne.symm fj,Ne.symm fm,add_assoc]

theorem fastest_needed_above_partition (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (vs : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (room : 2*c ≤ a+d)
    (gain : (∑ i,S.v i)/2<S.L) : ¬ OffEnds S 3 := by
  intro off
  obtain ⟨N,nn,left,right⟩ := off.bounds
  obtain ⟨i,j,_,recurs⟩ := four_agents_recurrent_mixed_root S h gain
  obtain ⟨ij,s,t,sl,st,ts,zi,zj,_⟩ := recurs (N+4)
  have im : i≠3 := fun e => left s (by linarith) (e ▸ zi)
  have jm : j≠3 := fun e => left t (by linarith) (e ▸ zj)
  have select : ∀ i j : Fin 4, i≠j → i≠3 → j≠3 →
      ∃ f : Fin 4, f≠i ∧ f≠j ∧ f≠3 ∧ ∀ k : Fin 4, k=i ∨ k=j ∨ k=3 ∨ k=f := by decide
  obtain ⟨f,fi,fj,fm,labels⟩ := select i j ij im jm
  have slow (k : Fin 4) (ne : k≠3) : S.v k ≤ c := by
    rw [vs]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> first | exact ab.trans bc | exact bc | exact le_rfl | contradiction
  have af : a ≤ S.v f := by rw [vs]; fin_cases f <;> simp <;> linarith
  have sc := max_le (slow i im) (slow j jm)
  have vd : S.v 3=d := by rw [vs]; rfl
  obtain ⟨z,near,hit⟩ := handoff_forces_opposite S h i j 3 f labels (sum_for_handoff S.v i j f ij im jm fi fj fm labels)
    (sc.trans (vd ▸ cd)) (by linarith) gain s t (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) zi zj
  exact right z (by linarith [(abs_le.mp near).1]) hit

theorem fastest_cost_or_speed_gap (S : Schedule 4) (h : Patrols S) (a b c d U : ℝ)
    (vs : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : U<S.L) (part : (∑ i,S.v i)/2<S.L) :
    U < atlasCosts a b c d 2 ∨ U < atlasCosts a b c d 4 ∨ U < atlasCosts a b c d 5 ∨ a+d < 2*c := by
  rcases fast_interior_or_edge S h a b c d U vs ab bc cd gain part with e | e | e | off
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  right; right; right
  by_contra! gap
  apply fastest_needed_above_partition S h a b c d vs ab bc cd gap part
  exact ⟨⟨6,fun z hz => (off z hz).1⟩,⟨6,fun z hz he => (off z hz).2 (by change S.L-S.pos 3 z=0 at he; linarith)⟩⟩

end Patrolling
