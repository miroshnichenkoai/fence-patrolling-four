import Bound.HarmonicTeamCut
import Bound.PassageOptimum
import Bound.MidpointOmission
import Bound.RenewalCases
import Bound.ComplementaryCut
import Bound.EqualLeaders
import Bound.IsolatedThird
import Bound.ShortOmission
import Bound.SmallSpeedBound
import Bound.ThreeEqualBridge
import Bound.TeamCut
import Bound.OppositeHandoff

namespace Patrolling

namespace RenewalCoefficient

set_option maxHeartbeats 1500000 in
theorem sorted_limit (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (v : S.v=![a,b,c,d]) (an : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    S.L ≤ (81/152)*(a+b+c+d) := by
  by_contra! gain
  have base : (a+b+c+d)/2 ≤ (81/152)*(a+b+c+d) := by linarith
  have part : (∑ i,S.v i)/2 < S.L := by rw [v,Fin.sum_univ_four]; exact base.trans_lt gain
  have small := four_agents_small_speed_bound S h 0
  rw [v,Fin.sum_univ_four] at small
  change S.L ≤ (a+b+c+d)/2+6*a at small
  have ap : 0 < a := by linarith
  apply arithmetic a b c d an ab bc cd _ _ (gain.trans_le small) ap _ _ _ _ _ _ _ _ _
    _ _ (further S h a b c d v an ab bc cd gain part)
    (cross_case S h a b c d v ap ab bc cd gain part)
    (medium_case S h a b c d v ap ab bc cd gain part)
    (shared_third S h a b c d v ap ab bc cd gain part)
    (absent_board S h a b c d v ap ab bc cd gain part)
    (silence_case S h a b c d v ap ab bc cd gain part)
    (pinned_case S h a b c d v ap ab bc cd gain part)
  · by_contra no
    simp only [SlowVisitor,not_or,not_lt] at no
    obtain ⟨slow,p,q,r,s,t,u⟩ := no
    obtain ⟨i,l,w,high⟩ := atlas_edge_avoiding_slow S h a b c d (81/152) v an ab bc cd
      (by norm_num) gain 0 (by simpa [v] using slow)
    apply high.not_ge
    have choices : ∀ i : Fin 6, atlasLeft i≠0 → atlasRight i≠0 → i=3 ∨ i=4 ∨ i=5 := by decide
    rcases choices i l w with rfl | rfl | rfl
    · exact cost_of_parts p q
    · exact cost_of_parts r s
    · exact cost_of_parts t u
  · unfold ThreeEqual
    linarith only [gain,four_agents_three_equal_envelope S h a b c d v ab bc]
  · by_contra no
    simp only [FastReturn,not_or,not_lt] at no
    obtain ⟨p,q,r,s,t,u,last⟩ := no
    rcases fastest_cost_or_speed_gap S h a b c d _ v ab bc cd gain part with e | e | e | e
    · exact e.not_ge (cost_of_parts p q)
    · exact e.not_ge (cost_of_parts r s)
    · exact e.not_ge (cost_of_parts t u)
    · exact e.not_ge last
  · by_contra no
    simp only [SlowCut,not_or,not_lt] at no
    obtain ⟨p,q,r,s,t,u,w,z,last⟩ := no
    rcases first_pair_cut S h a b c d _ v ab bc cd gain with e | e | e | e | e
    · exact e.not_ge (cost_of_parts p q)
    · exact e.not_ge (cost_of_parts r s)
    · exact e.not_ge (cost_of_parts t u)
    · exact e.not_ge (cost_of_parts w z)
    · exact e.not_ge last
  · unfold Leader
    linarith only [gain,equal_leaders_envelope S h a b c d v ab bc cd]
  · by_contra no
    simp only [Third,not_or,not_lt] at no
    obtain ⟨l₁,l₂,p,q,r,s,t,u⟩ := no
    exact gain.not_ge ((four_agents_third_cut S h a b c d v ab bc cd).trans
      (max_le (max_le base (max_le l₁ l₂)) (max_le (cost_of_parts p q)
        (max_le (cost_of_parts r s) (cost_of_parts t u)))))
  · by_contra no
    simp only [Omit,not_or,not_lt] at no
    obtain ⟨p,q,r,s⟩ := no
    have cap := short_omission_bound S h a b c d v bc cd
    rw [max_def,max_def,max_def] at cap
    split_ifs at cap <;> linarith only [p,q,r,s,gain,cap]
  · by_contra no
    simp only [Coupled,not_or,not_lt] at no
    obtain ⟨low,p,q,r,s⟩ := no
    exact gain.not_ge ((four_agents_complementary_cut S h a b c d v ab bc cd).trans
      (max_le (by linarith only [low]) (max_le (cost_of_parts p q) (cost_of_parts r s))))
  · by_contra no
    simp only [MidOmit,not_or,not_lt] at no
    obtain ⟨hb,hc,hd⟩ := no
    let t := (2*((81/152)*(a+b+c+d))-6*a)/20
    have result := midpoint_omission_bound S h a b c d v t (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    dsimp [t] at result
    linarith only [gain,result]
  · by_contra no
    simp only [WideOmit,not_or,not_lt] at no
    obtain ⟨hb,hc,hd⟩ := no
    let t := (2*((81/152)*(a+b+c+d))-6*a)/41
    have result := wide_midpoint_omission_bound S h a b c d v t (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    dsimp [t] at result
    linarith only [gain,result]
  · by_contra no
    simp only [MiddleCut,not_or,not_lt] at no
    obtain ⟨low,p,q,r,s⟩ := no
    exact gain.not_ge ((four_agents_middle_cut S h a b c d v ab bc cd).trans
      (max_le (by linarith only [low]) (max_le (cost_of_parts p q) (cost_of_parts r s))))
  · by_contra no
    simp only [Midpoint,not_or,not_lt] at no
    obtain ⟨p,q,r⟩ := no
    have result := four_agents_midpoint_bound S h a b c d v ab bc cd
    simp only [max_def] at result
    split_ifs at result <;> linarith only [gain,base,p,q,r,result]

  · by_contra no
    simp only [HarmonicTeam,not_or,not_lt] at no
    obtain ⟨team,hc,cc,hd,low,p,q,r,t⟩ := no
    apply gain.not_ge
    apply harmonic_team_cut S h a b c d _ v (by linarith) ab bc cd team _ (cost_of_parts p q) (cost_of_parts r t)
    unfold handoffReach
    rw [max_eq_right bc, max_add, add_max, add_max]
    exact max_le (max_le (by linarith only [cc]) (by linarith only [low]))
      (max_le hc (by linarith only [hd]))

end RenewalCoefficient

theorem four_agents_bound_81_152 (S : Schedule 4) (h : Patrols S) :
    S.L ≤ (81/152)*∑ i,S.v i := by
  apply four_agents_bound_of_pair_obstructions _ (by norm_num) S h
  intro T hp a b c d v an ab bc cd gain
  exact (gain.not_ge (RenewalCoefficient.sorted_limit T hp a b c d v an ab bc cd)).elim

end Patrolling
