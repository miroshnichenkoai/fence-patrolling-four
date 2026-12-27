import Bound.CoupledHandoff

namespace Patrolling

noncomputable def responseCost (x b c d : ℝ) : ℝ :=
  handoffReach x c + max (min c (c*(3*d+b)/(2*(c+d)))) (d/2+atlasHarmonic b c)

private theorem response_shift (b c d : ℝ) (bp : 0 < b) (bc : b ≤ c) (cd : c ≤ d) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1/2 ∧
      (1/2+q)*c ≤ min c (c*(3*d+b)/(2*(c+d))) ∧
      b/2+(1-q)*d ≤ max (min c (c*(3*d+b)/(2*(c+d)))) (d/2+atlasHarmonic b c) := by
  have cp := bp.trans_le bc
  have dp := cp.trans_le cd
  have den : 0 < 2*(c+d) := by linarith
  let t := (2*d+b-c)/(2*(c+d))
  have tn : 0 ≤ t := div_nonneg (by linarith) den.le
  have eq : (1/2+t)*c=c*(3*d+b)/(2*(c+d)) := by
    unfold t; rw [eq_div_iff den.ne',mul_right_comm,add_mul,div_mul_cancel₀ _ den.ne']; ring
  have dual : b/2+(1-t)*d=(1/2+t)*c := by
    linarith only [show t*(2*(c+d))=2*d+b-c from div_mul_cancel₀ _ den.ne']
  rcases le_total t (1/2) with short|long
  · have cut : (1/2+t)*c ≤ c := by linarith only [mul_le_mul_of_nonneg_right short cp.le]
    refine ⟨t,tn,short,le_min cut eq.le,le_max_of_le_left ?_⟩
    rw [dual]; exact le_min cut eq.le
  have cut : c ≤ (1/2+t)*c := by linarith only [mul_le_mul_of_nonneg_right long cp.le]
  have low : b/2 ≤ atlasHarmonic b c := by
    unfold atlasHarmonic
    rw [le_div_iff₀ (by linarith : 0 < b+c)]
    linarith only [mul_le_mul_of_nonneg_left bc bp.le]
  exact ⟨1/2,by norm_num,le_rfl,le_min (by linarith) (by linarith),le_max_of_le_right (by linarith)⟩

theorem harmonic_complement (S : Schedule 4) (h : Patrols S)
    (x b c d : ℝ) (xp : 0 < x) (xc : x ≤ c) (bp : 0 < b) (bc : b ≤ c) (cd : c ≤ d) (i j : Fin 4)
    (all : ∀ k, k=i ∨ k=2 ∨ k=j ∨ k=3) (diff : j≠3)
    (ib : S.v i ≤ x) (jb : S.v j ≤ b) (vc : S.v 2=c) (vd : S.v 3=d)
    (wide : responseCost x b c d < S.L)
    (s t : ℝ) (late : 10 ≤ s) (close : |s-t| ≤ 1) (zi : S.pos i s=0) (zt : S.pos 2 t=0) :
    ∃ u v, 6 ≤ u ∧ |u-v| ≤ 1 ∧ S.pos j u=S.L ∧ S.pos 3 v=S.L := by
  let K := handoffReach x c
  let p := b/(b+c)
  have cp := bp.trans_le bc
  have den := add_pos bp cp
  have pn : 0 ≤ p := div_nonneg bp.le den.le
  have ph : p ≤ 1/2 := (div_le_iff₀ den).mpr (by linarith)
  have pc : p*c=atlasHarmonic b c := by unfold p atlasHarmonic; rw [div_mul_eq_mul_div]
  have pb : (1-p)*b=atlasHarmonic b c := by
    linarith only [pc,show p*(b+c)=b from div_mul_cancel₀ _ den.ne']
  have edge : max (S.v i) (S.v 2)=c := by rw [vc,max_eq_right (ib.trans xc)]
  obtain ⟨r,rs,_,pi,pj⟩ := pair_visit_center xp.le cp.le close
  rw [show 2*x*c/(x+c)=2*atlasHarmonic x c by unfold atlasHarmonic; ring] at pi pj
  have first : S.v i*(1/2+|r-s|) ≤ K :=
    (mul_le_mul_of_nonneg_right ib (by positivity)).trans pi
  have second : S.v 2*(1/2+|r-t|) ≤ K := by rwa [vc]
  obtain ⟨q,qn,qh,loc,cost⟩ := response_shift b c d bp bc cd
  let M := max (min c (c*(3*d+b)/(2*(c+d)))) (d/2+atlasHarmonic b c)
  change K+M < S.L at wide
  have price : d/2+atlasHarmonic b c ≤ M := le_max_right ..
  have pay : (1/2+q)*c ≤ M := loc.trans (le_max_left ..)
  have start : 9 ≤ r := by linarith [(abs_le.mp rs).1]
  have sw := complementary_switch_at_center S h i 2 j 3 all diff s t r K p q
    (by linarith) pn ph qn qh zi zt first second
    (by
      rw [edge,vd]
      apply lt_of_le_of_lt (add_le_add le_rfl _) wide
      rw [add_max]
      have m := mul_le_mul_of_nonneg_left jb (show 0 ≤ 1-p by linarith)
      exact max_le (by linarith) (max_le (by linarith) (by linarith)))
    (by
      rw [edge,vd]
      apply lt_of_le_of_lt (add_le_add le_rfl _) wide
      rw [add_max]
      exact max_le pay (max_le (by linarith) (by unfold M; linarith)))
  have shift : max p q ≤ 1/2 := max_le ph qh
  rcases sw with ⟨u,v,_,lo,uv,_,gap,left,right,_⟩ | ⟨u,v,_,lo,uv,_,gap,left,right,_⟩
  · exact ⟨u,v,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,left,right⟩
  exact ⟨v,u,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,right,left⟩

theorem harmonic_team_cut_with_response (S : Schedule 4) (h : Patrols S)
    (a b c d U : ℝ) (v : S.v=![a,b,c,d]) (bp : 0 < b) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (team : 2*b+c+d ≤ 2*U) (price : responseCost b b c d ≤ U)
    (ad : atlasCosts a b c d 2 ≤ U) (bd : atlasCosts a b c d 4 ≤ U) :
    S.L ≤ U := by
  by_contra! extra
  have small (i : Fin 4) (hi : i=0 ∨ i=1) : S.v i ≤ b := by
    rw [v]; rcases hi with rfl|rfl <;> simp; exact ab
  obtain ⟨i,j,hi,hj,root⟩ := four_agents_group_switch S h {0,1} 0 1 (by decide) (by decide)
    (by decide) b (fun k hk => small k (by simpa using hk))
    (by rw [v,Fin.sum_univ_four]; norm_num; linarith) 10
  have first : i=0 ∨ i=1 := by simpa using hi
  have second : j=2 ∨ j=3 := by fin_cases j <;> simp_all
  have forbid (T : Schedule 4) (pat : Patrols T) (vel : T.v=S.v) (len : T.L=S.L)
      (w : RootAt T i j 10) : False := by
    have cap (k) : T.v k ≤ d := by rw [vel,v]; fin_cases k <;> simp <;> linarith
    have ban (k) (hk : k=0 ∨ k=1) := no_close_visits_of_cost T pat d U cap
      (extra.trans_eq len.symm) k 3 (by rcases hk with rfl|rfl <;> decide) (by
        rw [vel,v]
        rcases hk with rfl|rfl
        · exact (atlas_costs_eq a b c d ab bc cd 2).1.le.trans ad
        exact (atlas_costs_eq a b c d ab bc cd 4).1.le.trans bd)
    obtain ⟨_,s,t,late,st,gap,z,e,_⟩ := w
    have close : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rcases second with rfl|rfl
    · obtain ⟨k,hk,all⟩ : ∃ k : Fin 4, (k=0 ∨ k=1) ∧ ∀ l, l=i ∨ l=2 ∨ l=k ∨ l=3 := by
        rcases first with rfl|rfl <;> decide
      obtain ⟨u,r,lu,near,y,f⟩ := harmonic_complement T pat b b c d bp bc bp bc cd i k all
        (by rcases hk with rfl|rfl <;> decide) (vel ▸ small i first) (vel ▸ small k hk)
        (by simp [vel,v]) (by simp [vel,v]) (by linarith) s t late close z e
      exact ban k hk u r lu near (Or.inr ⟨y,f⟩)
    exact ban i first s t (by linarith) close (Or.inl ⟨z,e⟩)
  exact root.elim (forbid S h rfl rfl) (forbid S.reflect h.reflect rfl rfl)

theorem harmonic_team_cut (S : Schedule 4) (h : Patrols S)
    (a b c d U : ℝ) (v : S.v=![a,b,c,d]) (bp : 0 < b) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (team : 2*b+c+d ≤ 2*U) (price : handoffReach b c+max c (d/2+atlasHarmonic b c) ≤ U)
    (ad : atlasCosts a b c d 2 ≤ U) (bd : atlasCosts a b c d 4 ≤ U) :
    S.L ≤ U := by
  apply harmonic_team_cut_with_response S h a b c d U v bp ab bc cd team _ ad bd
  exact le_trans (add_le_add le_rfl (max_le_max (min_le_left ..) le_rfl)) price

end Patrolling
