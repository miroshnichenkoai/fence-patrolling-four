import Bound.FiniteWindows
import Bound.AtlasEdges

namespace Patrolling

open Set

private theorem root_after (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L) (N : ℝ) :
    ∃ i j, RootAt S i j N := by
  have hx : (0 : ℝ) ∈ Icc 0 S.L := ⟨le_rfl,S.L_nonneg 0⟩
  obtain ⟨i,u,hu,hi⟩ := h 0 hx (max N 0+1) (by linarith [le_max_right N (0:ℝ)])
  obtain ⟨j,s,hs,hj,hji⟩ := twoAtEnd0_four S h hL u i
  obtain ⟨a,b,k,hki,ha,hab,hgap,h0,h1,hquiet⟩ := consecutive S h 0 hx i u
    (by linarith [hu.1,le_max_right N (0:ℝ)]) hi ⟨j,hji,s,hs,hj⟩
  exact ⟨i,k,hki.symm,a,b,by linarith [hu.1,le_max_left N (0:ℝ)],hab,hgap,h0,h1,hquiet⟩

private theorem root_after_excluding (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L)
    (f : Fin 4) (N : ℝ) (off : ∀ t, N≤t → S.pos f t ≠ 0) :
    ∃ i j, i ≠ f ∧ j ≠ f ∧ RootAt S i j N := by
  obtain ⟨i,j,hr⟩ := root_after S h hL N
  have keep := hr
  obtain ⟨_,u,v,hu,huv,_,hit,hit',_⟩ := hr
  exact ⟨i,j,fun hh => off u hu (hh ▸ hit),fun hh => off v (hu.trans huv) (hh ▸ hit'),keep⟩

private theorem right_root_of_switch (S : Schedule 4) {a b : Fin 4} {N t u : ℝ} (hN : N ≤ t)
    (hs : SwitchWithin S S.L t u a b) : RootAt S.reflect a b N := by
  obtain ⟨p,q,hne,hp,hpq,_,hq,ha,hb,hquiet⟩ := hs
  refine ⟨hne,p,q,hN.trans hp,hpq,hq,?_,?_,?_⟩
  · change S.L-S.pos a p=0; rw [ha,sub_self]
  · change S.L-S.pos b q=0; rw [hb,sub_self]
  · intro j s h1 h2 he
    change S.L-S.pos j s=0 at he
    exact hquiet j s h1 h2 (by linarith)

theorem root_avoiding_slow_agent (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L)
    (f : Fin 4) (hslow : 5*S.v f < S.L) (N : ℝ) :
    ∃ i j, i ≠ f ∧ j ≠ f ∧ (RootAt S i j N ∨ RootAt S.reflect i j N) := by
  let M := max N 0 + 3
  have hMN : N+3 ≤ M := by dsimp [M]; linarith [le_max_left N (0:ℝ)]
  have hM : 3≤M := by dsimp [M]; linarith [le_max_right N (0:ℝ)]
  by_cases left : ∃ t, M≤t ∧ S.pos f t=0
  case neg =>
    push Not at left
    obtain ⟨i,j,hif,hjf,hr⟩ := root_after_excluding S h hL f M left
    exact ⟨i,j,hif,hjf,Or.inl (hr.mono (by linarith))⟩
  obtain ⟨s,hs,hfs⟩ := left
  by_cases right : ∃ t, s≤t ∧ S.pos f t=S.L
  case neg =>
    push Not at right
    obtain ⟨i,j,hif,hjf,hr⟩ := root_after_excluding S.reflect h.reflect hL f s (by
      intro t ht he; change S.L - S.pos f t=0 at he; exact right t ht (by linarith))
    exact ⟨i,j,hif,hjf,Or.inr (hr.mono (by linarith))⟩
  obtain ⟨t,hst,hft⟩ := right
  have hmid : S.L/2 ∈ Icc (S.pos f s) (S.pos f t) := by rw [hfs,hft]; constructor <;> linarith [S.L_nonneg f]
  obtain ⟨m,hm,hit⟩ := intermediate_value_Icc hst (S.continuous_pos f).continuousOn hmid
  let start := m-5/2
  have hstart : 0≤ start := by dsimp [start]; linarith [hm.1]
  have hNs : N≤ start := by dsimp [start]; linarith [hm.1]
  have absent (p : ℝ) (hp : start ≤ p) (hpend : p < start+5) : S.pos f p ≠ 0 ∧ S.pos f p ≠ S.L := by
    have hd : |p-m| ≤ 5/2 := by dsimp [start] at hp hpend; rw [abs_le]; constructor <;> linarith
    have dist := (S.speed f p m).trans (mul_le_mul_of_nonneg_left hd (S.v_nonneg f))
    rw [hit,abs_le] at dist
    constructor <;> intro he <;> rw [he] at dist <;> linarith [dist.1,dist.2]
  rcases four_agents_switch_in_five S h hL start hstart with hleft | hright
  · obtain ⟨i,j,u,v,hne,hu,huv,hv,hgap,hi,hj,hq⟩ := hleft
    refine ⟨i,j,?_,?_,Or.inl ⟨hne,u,v,hNs.trans hu,huv,hgap,hi,hj,hq⟩⟩
    · rintro rfl; exact (absent u hu (huv.trans_lt hv)).1 hi
    · rintro rfl; exact (absent v (hu.trans huv) hv).1 hj
  · obtain ⟨i,j,hs⟩ := hright
    have keep := hs
    obtain ⟨u,v,_,hu,huv,hv,_,hi,hj,_⟩ := hs
    refine ⟨i,j,?_,?_,Or.inr (right_root_of_switch S hNs keep)⟩
    · rintro rfl; exact (absent u hu (huv.trans_lt hv)).2 hi
    · rintro rfl; exact (absent v (hu.trans huv) hv).2 hj

theorem atlas_edge_avoiding_slow (S : Schedule 4) (h : Patrols S) (a b c d C : ℝ)
    (hv : S.v = ![a,b,c,d]) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hC : 1/2 ≤ C) (hgain : C*(a+b+c+d) < S.L) (f : Fin 4) (slow : 5*S.v f ≤ C*(a+b+c+d)) :
    ∃ e : Fin 6, atlasLeft e ≠ f ∧ atlasRight e ≠ f ∧ C*(a+b+c+d) < atlasCosts a b c d e := by
  have hs : (∑ i,S.v i)/2 < S.L := by
    rw [hv,Fin.sum_univ_four]; change (a+b+c+d)/2<S.L
    nlinarith only [hgain,mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0≤a+b+c+d)]
  obtain ⟨i,j,hif,hjf,root⟩ := root_avoiding_slow_agent S h hs f (slow.trans_lt hgain) 6
  have hcap (i : Fin 4) : S.v i ≤ d := by rw [hv]; fin_cases i <;> simp <;> linarith
  have edge {T : Schedule 4} (ht : Patrols T) (hTv : T.v = S.v) (hT : T.L=S.L) (hr : RootAt T i j 6) :
      i≠j ∧ S.L ≤ pairBorderCost S.v d i j := by
    obtain ⟨hij,u,v,hu,huv,hgap,hi,hj,_⟩ := hr
    refine ⟨hij,?_⟩
    have bound := pair_border_bound T ht d (hTv ▸ hcap) i j hij u v (by norm_num; exact hu)
      (abs_le.mpr ⟨by linarith, by linarith⟩) hi hj
    simpa only [hT,hTv] using bound
  have hh : i≠j ∧ S.L ≤ pairBorderCost S.v d i j := root.elim (edge h rfl rfl) (edge h.reflect rfl rfl)
  have which : ∀ i j : Fin 4, i≠j → ∃ e : Fin 6, (atlasLeft e=i ∧ atlasRight e=j) ∨ (atlasLeft e=j ∧ atlasRight e=i) := by decide
  obtain ⟨e,forward | backward⟩ := which i j hh.1
  · obtain ⟨hl,hr⟩ := forward
    refine ⟨e,hl ▸ hif,hr ▸ hjf,?_⟩
    have hcost := (atlas_costs_eq a b c d hab hbc hcd e).1
    rw [hl,hr,← hv] at hcost
    exact hgain.trans_le (hh.2.trans_eq hcost)
  · obtain ⟨hl,hr⟩ := backward
    refine ⟨e,hl ▸ hjf,hr ▸ hif,?_⟩
    have hcost := (atlas_costs_eq a b c d hab hbc hcd e).2
    rw [hl,hr,← hv] at hcost
    exact hgain.trans_le (hh.2.trans_eq hcost)

end Patrolling
