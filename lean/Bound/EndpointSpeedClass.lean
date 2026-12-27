import Bound.OneOdd

namespace Patrolling

open Set

theorem leftmost_in_class_original {k : ℕ} (S : Schedule k) (h : Patrols S) (a : Fin k) :
    ∃ T : Schedule k, Patrols T ∧ T.v = S.v ∧ T.L = S.L ∧
      (∀ j, S.v j ≠ S.v a → ∀ t, T.pos j t = S.pos j t) ∧
      (∀ j, S.v j = S.v a → ∀ t, T.pos a t ≤ S.pos j t) ∧
      ∀ j, S.v j = S.v a → ∀ t, T.pos a t ≤ T.pos j t := by
  classical
  have build (F : Finset (Fin k)) (valid : ∀ j ∈ F, j ≠ a ∧ S.v j = S.v a) :
      ∃ T : Schedule k, Patrols T ∧ T.v = S.v ∧ T.L = S.L ∧
        (∀ j, j ≠ a → j ∉ F → ∀ t, T.pos j t = S.pos j t) ∧ (∀ t, T.pos a t ≤ S.pos a t) ∧
        ∀ j ∈ F, ∀ t, T.pos a t ≤ S.pos j t ∧ T.pos a t ≤ T.pos j t := by
    induction F using Finset.induction_on with
    | empty => exact ⟨S,h,rfl,rfl,fun _ _ _ _ => rfl,fun _ => le_rfl,by simp⟩
    | @insert b F hb ih =>
      obtain ⟨hba,he⟩ := valid b (Finset.mem_insert_self b F)
      obtain ⟨T,hT,hTv,hTL,keep,lower,ordered⟩ := ih (fun j hj => valid j (Finset.mem_insert_of_mem hj))
      have eqv : T.v a = T.v b := by rw [hTv,he]
      let U := T.sort2 a b eqv
      refine ⟨U,hT.sort2 (Ne.symm hba) eqv,hTv,hTL,?_,?_,?_⟩
      · intro j hja hnot t
        have hjb : j ≠ b := fun eq => hnot (Finset.mem_insert.mpr (Or.inl eq))
        have hj : j ∉ F := fun has => hnot (Finset.mem_insert_of_mem has)
        exact (T.sort2_pos_other hja hjb eqv t).trans (keep j hja hj t)
      · intro t
        change (T.sort2 a b eqv).pos a t ≤ _
        rw [T.sort2_pos_left]
        exact (min_le_left _ _).trans (lower t)
      · intro j hj t
        change (T.sort2 a b eqv).pos a t ≤ _ ∧ (T.sort2 a b eqv).pos a t ≤ (T.sort2 a b eqv).pos j t
        rw [T.sort2_pos_left]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [T.sort2_pos_right (Ne.symm hba), ← keep _ hba hb t]
          exact ⟨min_le_right _ _, (min_le_left _ _).trans (le_max_left _ _)⟩
        · have hja := (valid j (Finset.mem_insert_of_mem hj)).1
          have hjb : j ≠ b := fun h => hb (h ▸ hj)
          rw [T.sort2_pos_other hja hjb]
          exact ⟨(min_le_left _ _).trans (ordered j hj t).1,(min_le_left _ _).trans (ordered j hj t).2⟩
  let F := Finset.univ.filter fun j => j ≠ a ∧ S.v j = S.v a
  obtain ⟨T,hT,hTv,hTL,keep,lower,ordered⟩ := build F (fun j hj => (Finset.mem_filter.mp hj).2)
  refine ⟨T,hT,hTv,hTL,fun j hd => keep j (fun eq => hd (eq ▸ rfl))
    (fun hj => hd (Finset.mem_filter.mp hj).2.2), ?_, ?_⟩
  · intro j hj t
    by_cases hja : j=a
    · exact hja ▸ lower t
    · exact (ordered j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hja,hj⟩) t).1
  · intro j hj t
    by_cases hja : j=a
    · exact hja ▸ le_rfl
    · exact (ordered j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hja,hj⟩) t).2

theorem leftmost_in_class {k : ℕ} (S : Schedule k) (h : Patrols S) (a : Fin k) :
    ∃ T : Schedule k, Patrols T ∧ T.v = S.v ∧ T.L = S.L ∧
      (∀ j, S.v j ≠ S.v a → ∀ t, T.pos j t = S.pos j t) ∧
      (∀ t, T.pos a t ≤ S.pos a t) ∧ ∀ j, S.v j = S.v a → ∀ t, T.pos a t ≤ T.pos j t := by
  obtain ⟨T,hT,hv,hL,keep,lower,order⟩ := leftmost_in_class_original S h a
  exact ⟨T,hT,hv,hL,keep,lower a rfl,order⟩

private theorem other_speed_at_left (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L) (a : Fin 4) (N : ℝ) :
    ∃ (j : Fin 4) (t : ℝ), S.v j ≠ S.v a ∧ N ≤ t ∧ S.pos j t = 0 := by
  by_contra! hno
  obtain ⟨T,hT,hv,hL',keep,_,ordered⟩ := leftmost_in_class S h a
  have hlen : (∑ i, T.v i)/2 < T.L := by rwa [hv,hL']
  refine lemmaA_of' three_agents_all T hT hlen (max N 0) (le_max_right _ _) a ?_
  intro j t ht hj
  by_cases he : S.v j = S.v a
  · exact le_antisymm ((ordered j he t).trans hj.le) (T.inside a t).1
  · have hjs := (keep j he t).symm.trans hj
    exact (hno j t he ((le_max_left _ _).trans ht) hjs).elim

theorem four_agents_other_speed_at_end (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L)
    (a : Fin 4) (x : ℝ) (hx : x = 0 ∨ x = S.L) (N : ℝ) :
    ∃ (j : Fin 4) (t : ℝ), S.v j ≠ S.v a ∧ N ≤ t ∧ S.pos j t = x := by
  rcases hx with rfl | rfl
  · exact other_speed_at_left S h hL a N
  · obtain ⟨j,t,hd,ht,hp⟩ := other_speed_at_left S.reflect h.reflect hL a N
    change S.L - S.pos j t = 0 at hp
    exact ⟨j,t,hd,ht,by linarith⟩

theorem root_between_teams {k : ℕ} (S : Schedule k) (h : Patrols S) (P : Fin k → Prop)
    (a b : Fin k) (inside : P a) (outside : ¬P b) {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (ha : S.pos a t=0) (hb : S.pos b r=0) : ∃ i j, P i ∧ ¬P j ∧ RootAt S i j t := by
  let B : Set ℝ := Icc t r ∩ ⋃ j : Fin k, {u | ¬P j ∧ S.pos j u = 0}
  have closed (p : Fin k → Prop) : IsClosed (⋃ j : Fin k, {u | p j ∧ S.pos j u = 0}) := by
    apply isClosed_iUnion_of_finite
    intro j; by_cases hj : p j <;> simp [hj, S.isClosed_visits]
  have hB : IsCompact B := isCompact_Icc.inter_right (closed _)
  have hrB : r ∈ B := ⟨⟨htr,le_rfl⟩,mem_iUnion.mpr ⟨b,outside,hb⟩⟩
  let v := sInf B
  have hv : v ∈ B := hB.sInf_mem ⟨r, hrB⟩
  obtain ⟨j, hj, hjv⟩ := mem_iUnion.mp hv.2
  let A : Set ℝ := Icc t v ∩ ⋃ i : Fin k, {u | P i ∧ S.pos i u = 0}
  have hA : IsCompact A := isCompact_Icc.inter_right (closed _)
  have htA : t ∈ A := ⟨⟨le_rfl,hv.1.1⟩,mem_iUnion.mpr ⟨a,inside,ha⟩⟩
  let u := sSup A
  have hu : u ∈ A := hA.sSup_mem ⟨t, htA⟩
  obtain ⟨i, hi, hiu⟩ := mem_iUnion.mp hu.2
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have no_visit (c : Fin k) (s : ℝ) (hus : u < s) (hsv : s < v) (hs : S.pos c s = 0) : False := by
    have hts := hu.1.1.trans hus.le
    by_cases hc : P c
    · have hmem : s ∈ A := ⟨⟨hts,hsv.le⟩,mem_iUnion.mpr ⟨c,hc,hs⟩⟩
      exact (not_le_of_gt hus) (le_csSup hA.bddAbove hmem)
    · have hmem : s ∈ B := ⟨⟨hts,hsv.le.trans hv.1.2⟩,mem_iUnion.mpr ⟨c,hc,hs⟩⟩
      exact (not_le_of_gt hsv) (csInf_le hB.bddBelow hmem)
  have gap : v ≤ u+1 := by
    by_contra! hgap
    obtain ⟨c,s,hs,hsp⟩ := h 0 ⟨le_rfl,S.L_nonneg a⟩ v (by linarith [hu.1.1])
    exact no_visit c s (by linarith [hs.1]) hs.2 hsp
  exact ⟨i,j,hi,hj,hij,u,v,hu.1.1,hu.1.2,gap,hiu,hjv,no_visit⟩

private theorem mixed_root_between (S : Schedule 4) (h : Patrols S) (a b : Fin 4) (hd : S.v a ≠ S.v b)
    {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (ha : S.pos a t = 0) (hb : S.pos b r = 0) :
    ∃ i j, S.v i ≠ S.v j ∧ RootAt S i j t := by
  obtain ⟨i,j,hi,hj,root⟩ := root_between_teams S h (fun i => S.v i=S.v a) a b rfl hd.symm ht htr ha hb
  exact ⟨i,j,fun e => hj (e.symm.trans hi),root⟩

theorem four_agents_recurrent_mixed_root (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i)/2 < S.L) :
    ∃ a b : Fin 4, S.v a ≠ S.v b ∧ ∀ N : ℝ, RootAt S a b N := by
  classical
  have every (N : ℝ) : ∃ a b : Fin 4, S.v a ≠ S.v b ∧ RootAt S a b N := by
    obtain ⟨i,t,ht,hi⟩ := h 0 ⟨le_rfl,S.L_nonneg 0⟩ (max N 0 + 1) (by linarith [le_max_right N (0:ℝ)])
    have late : max N 0 ≤ t := by linarith [ht.1]
    obtain ⟨j,r,hji,htr,hj⟩ := other_speed_at_left S h hL i t
    obtain ⟨a,b,hd,root⟩ := mixed_root_between S h i j (Ne.symm hji) ((le_max_right _ _).trans late) htr hi hj
    exact ⟨a,b,hd,root.mono ((le_max_left _ _).trans late)⟩
  by_contra! hnone
  have each (a b : Fin 4) : ∃ N : ℝ, S.v a ≠ S.v b → ¬ RootAt S a b N := by
    by_cases hd : S.v a = S.v b
    · exact ⟨0,fun h => (h hd).elim⟩
    · obtain ⟨N,hN⟩ := hnone a b hd
      exact ⟨N,fun _ => hN⟩
  choose n hn using each
  let M := ∑ a : Fin 4, ∑ b : Fin 4, |n a b|
  obtain ⟨a,b,hd,root⟩ := every M
  have h1 : |n a b| ≤ ∑ j : Fin 4, |n a j| := Finset.single_le_sum (fun j _ => abs_nonneg (n a j)) (Finset.mem_univ b)
  have h2 : (∑ j : Fin 4, |n a j|) ≤ M := Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun j _ => abs_nonneg (n c j)) (Finset.mem_univ a)
  exact hn a b hd (root.mono ((le_abs_self _).trans (h1.trans h2)))

end Patrolling
