import Bound.ContactRenewal
import Bound.RenewalTeams

namespace Patrolling.RenewalCoefficient

open Set

noncomputable abbrev threshold (a b c d : ℝ) : ℝ := (81/152)*(a+b+c+d)

def Apart (S : Schedule 4) (i j : Fin 4) : Prop :=
  ∀ s t, 10 ≤ s → 10 ≤ t → |s-t| ≤ 1 →
    ¬ ((S.pos i s=0 ∧ S.pos j t=0) ∨ (S.pos i s=S.L ∧ S.pos j t=S.L))

theorem Apart.symm {S : Schedule 4} {i j : Fin 4} (h : Apart S i j) : Apart S j i := by
  intro s t hs ht near hit
  apply h t s ht hs (by rwa [abs_sub_comm])
  exact hit.imp And.symm And.symm

theorem slow_contact_midpoint (S : Schedule 4) (a b c d : ℝ)
    (v : S.v=![a,b,c,d]) (ab : a ≤ b) (s t : ℝ) (near : |s-t| ≤ 1)
    (z : S.pos 0 s=0) (e : S.pos 1 t=0) :
    let r := (s+t)/2
    S.pos 0 r ≤ b/2 ∧ S.pos 1 r ≤ b/2 := by
  intro r
  have rs : |r-s| ≤ 1/2 ∧ |r-t| ≤ 1/2 := by
    obtain ⟨l,u⟩ := abs_le.mp near
    dsimp [r]; constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have x := (abs_le.mp ((S.speed 0 r s).trans (mul_le_mul_of_nonneg_left rs.1 (S.v_nonneg 0)))).2
  have y := (abs_le.mp ((S.speed 1 r t).trans (mul_le_mul_of_nonneg_left rs.2 (S.v_nonneg 1)))).2
  rw [z,show S.v 0=a by simp [v]] at x
  rw [e,show S.v 1=b by simp [v]] at y
  exact ⟨by linarith,by linarith⟩

set_option maxHeartbeats 1300000 in
private theorem left_contact (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (s t : ℝ) (ls : 10 ≤ s) (lt : 10 ≤ t) (near : |s-t| ≤ 1)
    (z : S.pos 0 s=0) (e : S.pos 1 t=0) : ContactTests a b c d := by
  let U := threshold a b c d
  have base : (a+b+c+d)/2 ≤ U := by unfold U threshold; linarith
  change U < S.L at gain
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have third (low : 3*atlasHarmonic b c+d/2 ≤ U) : endTrapCost b c+d/2 < S.L := by
    unfold endTrapCost; rw [max_def]; split <;> linarith
  let r := (s+t)/2
  have rl : 10 ≤ r := by dsimp [r]; linarith
  have joint := slow_contact_midpoint S a b c d v ab s t near z e
  have renew (delay : ℝ) (dn : 0 ≤ delay) (dh : delay ≤ 1/2) :
      b < 2*(1-delay)*a ∨ U < (b+c+d)/2 ∨
      U < b/2+2*atlasHarmonic b c+d/2 ∨ U < (5/2+delay)*atlasHarmonic b c+d/2 ∨
      U < (b+d)/2+atlasHarmonic c d ∨ U < b/2+2*atlasHarmonic b d+atlasHarmonic c d ∨
      U < (5/2+delay)*atlasHarmonic b d+atlasHarmonic c d := by
    by_contra! no
    obtain ⟨ratio,p,q,k,m,n,l⟩ := no
    apply gain.not_ge
    apply (joint_renewal_bound S h a b c d r delay v ab bc cd (by linarith)
      joint dn dh (by linarith)).trans
    refine max_le base (max_le ?_ ?_)
    · unfold renewalCost stripEntryCost
      rw [max_eq_right bc, max_add, add_max, max_add]
      exact max_le (max_le (by linarith only [p]) q) k
    unfold renewalCost stripEntryCost
    rw [max_eq_right (bc.trans cd), max_add, add_max, max_add]
    exact max_le (max_le (by linarith only [m]) n) l
  refine ⟨?_,?_,?_,?_,?_⟩
  · have H := pair_border_bound S h d cap 0 1 (by decide) s t (by norm_num; linarith) near z e
    rw [v] at H
    have low := H.trans ((atlas_costs_eq a b c d ab bc cd 0).1.le)
    change S.L ≤ max (b/2) (2*atlasHarmonic a b)+atlasHarmonic c d+atlasHarmonic d d at low
    unfold ContactPair
    rw [max_def] at low; split at low
    · exact Or.inr (gain.trans_le low)
    · exact Or.inl (gain.trans_le low)
  · by_contra no
    simp only [ContactTrap,not_or,not_lt] at no
    have H := slow_exchange_limit S h a b c d v ab bc cd s t (by linarith) (by linarith) near z e
    apply H.not_gt
    apply max_lt (base.trans_lt gain)
    apply max_lt (third no.1)
    unfold endTrapCost; rw [max_def]; split
    · exact no.2.1.trans_lt gain
    · exact no.2.2.trans_lt gain
  · by_contra no
    simp only [ContactBridge,not_or,not_lt] at no
    obtain ⟨low,one,two,ad1,ad2,bd1,bd2⟩ := no
    apply end_trap_alternative S h a b c d r v ab bc cd (by linarith) joint
      (base.trans_lt gain) (third low) (stripEntryCost b d)
    · unfold stripEntryCost
      rw [max_eq_right (bc.trans cd),max_def]; split <;> dsimp only [U,threshold] at gain <;> linarith only [gain,one,two]
    right
    refine ⟨rfl,?_⟩
    intro i slow p q lp _ close atP atQ
    have cost : pairBorderCost S.v d i 3 ≤ U := by
      rw [v]
      rcases slow with rfl | rfl
      · apply (atlas_costs_eq a b c d ab bc cd 2).1.le.trans
        change max (d/2) (2*atlasHarmonic a d)+atlasHarmonic b d+atlasHarmonic c d ≤ U
        rw [max_def]; split
        · exact ad2
        · exact ad1
      · apply (atlas_costs_eq a b c d ab bc cd 4).1.le.trans
        change max (d/2) (2*atlasHarmonic b d)+atlasHarmonic a d+atlasHarmonic c d ≤ U
        rw [max_def]; split
        · exact bd2
        · exact bd1
    exact no_close_visits_of_cost S h d U cap gain i 3 (by omega) cost p q (by linarith) close (Or.inl ⟨atP,atQ⟩)
  · simpa only [Renewed,show 2*(1-1/3:ℝ)=4/3 by norm_num,show (5/2+1/3:ℝ)=17/6 by norm_num]
      using renew (1/3) (by norm_num) (by norm_num)
  · simpa only [EarlyRenewal,show 2*(1-3/10:ℝ)=7/5 by norm_num,show (5/2+3/10:ℝ)=14/5 by norm_num]
      using renew (3/10) (by norm_num) (by norm_num)

theorem no_first_pair (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (no : ¬ContactTests a b c d) : Apart S 0 1 := by
  intro s t ls lt near hit
  apply no
  rcases hit with ⟨z,e⟩ | ⟨z,e⟩
  · exact left_contact S h a b c d v an ab bc cd gain s t ls lt near z e
  · exact left_contact S.reflect h.reflect a b c d v an ab bc cd gain s t ls lt near
      (by change S.L-S.pos 0 s=0; linarith) (by change S.L-S.pos 1 t=0; linarith)

theorem apart_cost (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    {U : ℝ} (gain : U < S.L) (e : Fin 6)
    (price : atlasCosts a b c d e ≤ U) : Apart S (atlasLeft e) (atlasRight e) := by
  have cap (i) : S.v i ≤ d := by rw [v]; fin_cases i <;> simp <;> linarith
  have ne : atlasLeft e ≠ atlasRight e := by fin_cases e <;> decide
  intro s t ls _ near
  exact no_close_visits_of_cost S h d _ cap gain _ _ ne
    (by rw [v,(atlas_costs_eq a b c d ab bc cd e).1]; exact price) s t (by linarith) near

theorem Apart.roots {S : Schedule 4} {i j : Fin 4} (h : Apart S i j) :
    ¬RootAt S i j 10 ∧ ¬RootAt S.reflect i j 10 := by
  constructor
  · rintro ⟨_,s,t,late,st,gap,z,e,_⟩
    exact h s t late (late.trans st) (abs_le.mpr ⟨by linarith,by linarith⟩) (Or.inl ⟨z,e⟩)
  · rintro ⟨_,s,t,late,st,gap,z,e,_⟩
    change S.L-S.pos i s=0 at z
    change S.L-S.pos j t=0 at e
    exact h s t late (late.trans st) (abs_le.mpr ⟨by linarith,by linarith⟩) (Or.inr ⟨by linarith,by linarith⟩)

theorem separate_teams (S : Schedule 4) (h : Patrols S)
    (gain : (∑ i,S.v i)/2 < S.L) (short : ∀ i,S.v i < S.L)
    (g o f m : Fin 4) (all : ∀ i, i=g ∨ i=o ∨ i=f ∨ i=m)
    (apart : Apart S g o) (miss : ∀ j, j≠m → Apart S m j) :
    ∃ T : Schedule 4, Patrols T ∧ T.v=S.v ∧ T.L=S.L ∧
      (∀ i t,10 ≤ t → T.pos i t=0 → i=g ∨ i=f) ∧
      (∀ i t,10 ≤ t → T.pos i t=T.L → i=o ∨ i=f) := by
  rcases endpoint_roster_of_obstructions S h g o f m all 10 (by norm_num) gain short
      (fun j ne => (miss j ne).roots) apart with both | ⟨left,right⟩
  · exact ⟨S,h,rfl,rfl,both⟩
  · exact ⟨S.reflect,h.reflect,rfl,rfl,
      fun i t ht eq => right i t ht (by change S.L-S.pos i t=0 at eq; linarith),
      fun i t ht eq => left i t ht (by change S.L-S.pos i t=S.L at eq; linarith)⟩

theorem cost_of_parts {x y z w U : ℝ} (one : x+z+w ≤ U) (two : y+z+w ≤ U) :
    max x y+z+w ≤ U := by rw [max_def]; split <;> assumption

theorem further (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (part : (∑ i,S.v i)/2 < S.L) : Further a b c d := by
  by_contra no
  simp only [Further,not_or,not_lt] at no
  obtain ⟨none,p,q,r,s,t,u,w,z⟩ := no
  have H := apart_cost S h a b c d v ab bc cd gain
  have first := no_first_pair S h a b c d v an ab bc cd gain none
  have ac : Apart S 0 2 := H 1 (cost_of_parts p q)
  have bd : Apart S 1 3 := H 4 (cost_of_parts t u)
  have middle : Apart S 1 2 := H 3 (cost_of_parts r s)
  have last : Apart S 2 3 := H 5 (cost_of_parts w z)
  have away (i : Fin 4) (all : ∀ j, j≠i → Apart S i j) : OffEnds S i :=
    ⟨⟨10,absent_of_no_outgoing S h part i 10 (by norm_num) (fun j ne => (all j ne).roots.1)⟩,
      ⟨10,absent_of_no_outgoing S.reflect h.reflect part i 10 (by norm_num) (fun j ne => (all j ne).roots.2)⟩⟩
  apply offEnds_two S h part 1 2 (by decide)
  · apply away
    intro j ne
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact first.symm
    · exact (ne rfl).elim
    · exact middle
    · exact bd
  · apply away
    intro j ne
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact ac.symm
    · exact middle.symm
    · exact (ne rfl).elim
    · exact last

theorem shared_third (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (part : (∑ i,S.v i)/2 < S.L) : BC a b c d := by
  by_contra no
  simp only [BC,not_or,not_lt] at no
  obtain ⟨none,top,p,q,r,s,t,u,g1,g2,g3,g4⟩ := no
  have H := apart_cost S h a b c d v ab bc cd gain
  have first := no_first_pair S h a b c d v ap.le ab bc cd gain none
  have ac : Apart S 0 2 := H 1 (cost_of_parts p q)
  have ad : Apart S 0 3 := H 2 (cost_of_parts r s)
  have bd : Apart S 1 3 := H 4 (cost_of_parts t u)
  have long : d < S.L := top.trans_lt gain
  have short (i) : S.v i < S.L := by rw [v]; fin_cases i <;> simp <;> linarith
  obtain ⟨T,pat,vel,len,left,right⟩ := separate_teams S h part short 1 3 2 0 (by decide) bd (by
    intro j ne
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact first
    · exact ac
    · exact ad)
  have better : (∑ i,T.v i)/2 < T.L := by rwa [vel,len]
  have zero := shared_at_zero T pat 2 1 10 better (by
    intro i w late hit
    rcases left i w late hit with rfl | rfl
    · exact Or.inr hit
    · exact Or.inl hit)
  have full : T.L∈T.recurrentPositions 2 := by
    intro N
    obtain ⟨i,w,hw,eq,ne⟩ := twoAtEnd0_four T.reflect pat.reflect better (max N 10) 3
    change T.L-T.pos i w=0 at eq
    have same := (right i w ((le_max_right ..).trans hw) (by linarith)).resolve_left ne
    subst i
    exact ⟨w,(le_max_left ..).trans hw,by linarith⟩
  have cap := crossing_team_limit T pat a b c d 10 (vel.trans v) ab bc cd
    (by linarith) (by norm_num) (by linarith) left zero full
  rw [len] at cap
  apply gain.not_ge
  apply cap.trans
  have flip : atlasHarmonic c a=atlasHarmonic a c := by unfold atlasHarmonic; rw [mul_comm c a,add_comm c a]
  unfold stripEntryCost
  rw [max_eq_left (ab.trans bc),max_eq_right cd,flip]
  unfold threshold
  apply max_le
  · rw [max_def]; split <;> linarith only [g1,g2]
  · rw [max_def]; split <;> linarith only [g3,g4]

end Patrolling.RenewalCoefficient
