import Bound.CoupledHandoff

namespace Patrolling

private theorem complementary_cut_at_zero (S : Schedule 4) (h : Patrols S)
    (c d : ℝ) (cd : c ≤ d) (i j m : Fin 4)
    (all : ∀ k, k=i ∨ k=j ∨ k=m ∨ k=3) (diff : m≠3)
    (first : S.v i ≤ c) (second : S.v j ≤ c) (other : S.v m ≤ c) (top : S.v 3=d)
    (gain : (S.v i+S.v j+c+d)/2 < S.L)
    (s t : ℝ) (late : 10 ≤ s) (close : |s-t| ≤ 1) (zi : S.pos i s=0) (zj : S.pos j t=0) :
    ∃ u v, 6 ≤ u ∧ |u-v| ≤ 1 ∧ S.pos m u=S.L ∧ S.pos 3 v=S.L := by
  let K := handoffReach (S.v i) (S.v j)
  have small : K ≤ (S.v i+S.v j)/2 := handoff_reach_mean _ _ (S.v_nonneg i) (S.v_nonneg j)
  obtain ⟨r,rs,_,pi,pj⟩ := pair_visit_center (S.v_nonneg i) (S.v_nonneg j) close
  have eq : 2*S.v i*S.v j/(S.v i+S.v j)=2*atlasHarmonic (S.v i) (S.v j) := by
    unfold atlasHarmonic; ring
  rw [eq] at pi pj
  have edge : max (S.v i) (S.v j) ≤ c := max_le first second
  have start : 9 ≤ r := by linarith [(abs_le.mp rs).1]
  have sw := complementary_switch_at_center S h i j m 3 all diff s t r K (1/2) (1/2)
    (by linarith) (by norm_num) le_rfl (by norm_num) le_rfl zi zj pi pj
    (by rw [add_max]; apply max_lt <;> first | linarith | rw [←add_assoc,add_max]; apply max_lt <;> linarith)
    (by rw [add_max]; apply max_lt <;> first | linarith | rw [←add_assoc,add_max]; apply max_lt <;> linarith)
  simp only [max_self] at sw
  rcases sw with ⟨u,v,_,lo,uv,_,gap,left,right,_⟩ | ⟨u,v,_,lo,uv,_,gap,left,right,_⟩
  · exact ⟨u,v,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,left,right⟩
  · exact ⟨v,u,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,right,left⟩

theorem four_agents_team_cut (S : Schedule 4) (h : Patrols S) (g o m : Fin 4)
    (all : ∀ i, i=g ∨ i=o ∨ i=m ∨ i=3) (go : g≠o) (gf : g≠3) (of' : o≠3) (mf : m≠3)
    (c d : ℝ) (cap : ∀ i, i≠3 → S.v i ≤ c) (top : S.v 3=d) (cd : c ≤ d)
    (budget : (∑ i, if i∈({g,o} : Finset (Fin 4)) then max (S.v g) (S.v o) else S.v i)
      ≤ max (S.v g) (S.v o)+S.v m+c+d) :
    S.L ≤ max ((max (S.v g) (S.v o)+S.v m+c+d)/2)
      (max (pairBorderCost S.v d g 3) (pairBorderCost S.v d o 3)) := by
  by_contra! extra
  obtain ⟨gain,cost⟩ := max_lt_iff.mp extra
  have team (i) (mem : i=g ∨ i=o) : S.v i ≤ max (S.v g) (S.v o) := by
    rcases mem with rfl|rfl
    · exact le_max_left ..
    · exact le_max_right ..
  obtain ⟨i,j,hi,hj,root⟩ := four_agents_group_switch S h {g,o} g o (by simp) (by simp)
    go (max (S.v g) (S.v o)) (fun k hk => team k (by simpa using hk))
    (by linarith only [budget,gain]) 10
  have first : i=g ∨ i=o := by simpa using hi
  have second : j=m ∨ j=3 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    have := all j
    tauto
  have forbid (T : Schedule 4) (pat : Patrols T) (vel : T.v=S.v) (len : T.L=S.L)
      (w : RootAt T i j 10) : False := by
    have high (k) : T.v k ≤ d := by
      rw [vel]
      by_cases last : k=3
      · rw [last,top]
      exact (cap k last).trans cd
    have ban (k : Fin 4) (hk : k=g ∨ k=o) := no_close_visits_of_cost T pat d _ high
      (cost.trans_eq len.symm) k 3 (by rcases hk with rfl|rfl <;> assumption) (by
        rw [vel]
        rcases hk with rfl | rfl
        · exact le_max_left ..
        · exact le_max_right ..)
    obtain ⟨_,s,t,late,st,gap,z,e,_⟩ := w
    have close : |s-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rcases second with jm | rfl
    · subst j
      obtain ⟨k,hk,cover⟩ : ∃ k, (k=g ∨ k=o) ∧ ∀ l : Fin 4, l=i ∨ l=m ∨ l=k ∨ l=3 := by
        rcases first with rfl | rfl
        · exact ⟨o,Or.inr rfl,fun l => by have := all l; tauto⟩
        · exact ⟨g,Or.inl rfl,fun l => by have := all l; tauto⟩
      have off (l : Fin 4) (hl : l=g ∨ l=o) : l≠3 := by rcases hl with rfl|rfl <;> assumption
      obtain ⟨u,r,lu,near,y,f⟩ := complementary_cut_at_zero T pat c d cd i m k cover (off k hk)
        (vel.symm ▸ cap i (off i first)) (vel.symm ▸ cap m mf) (vel.symm ▸ cap k (off k hk))
        (by rwa [vel]) (by rw [vel,len]; linarith [team i first]) s t late close z e
      exact ban k hk u r lu near (Or.inr ⟨y,f⟩)
    · exact ban i first s t (by linarith) close (Or.inl ⟨z,e⟩)
  exact root.elim (forbid S h rfl rfl) (forbid S.reflect h.reflect rfl rfl)

theorem four_agents_complementary_cut (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    S.L ≤ max ((b+2*c+d)/2) (max (atlasCosts a b c d 2) (atlasCosts a b c d 4)) := by
  have bound := four_agents_team_cut S h 0 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) c d (by intro i ne; rw [v]; fin_cases i <;> simp_all; linarith)
    (by rw [v]; rfl) cd (by rw [v,Fin.sum_univ_four]; norm_num [max_eq_right ab]; linarith)
  rw [v, (show max (![a,b,c,d] 0) (![a,b,c,d] 1) + ![a,b,c,d] 2+c+d=b+2*c+d by
    simp [max_eq_right ab]; ring)] at bound
  exact bound.trans (max_le_max le_rfl (max_le_max (atlas_costs_eq a b c d ab bc cd 2).1.le
    (atlas_costs_eq a b c d ab bc cd 4).1.le))

theorem four_agents_middle_cut (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    S.L ≤ max ((a+2*c+d)/2) (max (atlasCosts a b c d 4) (atlasCosts a b c d 5)) := by
  have bound := four_agents_team_cut S h 1 2 0 (by decide) (by decide) (by decide) (by decide)
    (by decide) c d (by intro i ne; rw [v]; fin_cases i <;> simp_all; linarith)
    (by rw [v]; rfl) cd (by rw [v,Fin.sum_univ_four]; norm_num [max_eq_right bc]; linarith)
  rw [v, (show max (![a,b,c,d] 1) (![a,b,c,d] 2) + ![a,b,c,d] 0+c+d=a+2*c+d by
    simp [max_eq_right bc]; ring)] at bound
  exact bound.trans (max_le_max le_rfl (max_le_max (atlas_costs_eq a b c d ab bc cd 4).1.le
    (atlas_costs_eq a b c d ab bc cd 5).1.le))

end Patrolling
