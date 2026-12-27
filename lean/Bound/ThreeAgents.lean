import Patrolling.ThreeAgents
import Patrolling.Tools
import Bound.SingleAgentHorizon

namespace Patrolling

theorem pair_between {k : ℕ} (S : Schedule k) (h : Patrols S) (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (A B : Fin k)
    (t s : ℝ) (ht : 1 ≤ t) (hts : t ≤ s) (hA : S.pos A t = x) (hB : S.pos B s = x)
    (hthird : ∀ c u, c ≠ A → c ≠ B → t < u → u < s → S.pos c u ≠ x) :
    ∃ g f : ℝ, t ≤ g ∧ g ≤ f ∧ f ≤ s ∧ f ≤ g + 1 ∧ S.pos A g = x ∧ S.pos B f = x :=
  pair_between_through S (h.through s) x hx A B t s ht hts hA hB hthird le_rfl

theorem lemmaA_four (S : Schedule 4) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (i : Fin 4) (honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = i) : False :=
  lemmaA_of three_agents_all S h hL t₀ ht₀ i honly

theorem three_agents_fast_or_slow_root_through_precise (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H)
    (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P≠Q) (hPR : P≠R) (hQR : Q≠R)
    (hRQ : S.v R≤S.v Q) (hQP : S.v Q≤S.v P) (hL : (S.v P+S.v Q+S.v R)/2<S.L)
    (x t₁ t₂ : ℝ) (hx : x=0 ∨ x=S.L)
    (hstart : 3 + S.L/S.v P ≤ t₁)
    (hendP : t₁+S.L/S.v P+3*(S.L/(S.v P+S.v Q+S.v R)) ≤ H)
    (hendR : t₂+3*(S.L/(S.v P+S.v Q+S.v R)) ≤ H) (h12 : t₁≤t₂) (h21 : t₂≤t₁+1)
    (hfirst : S.pos P t₁=x ∨ S.pos R t₁=x) (hQ : S.pos Q t₂=x) : False := by
  suffices left : ∀ T : Schedule 3, PatrolsThrough T H → T.L=S.L → T.v=S.v →
      (T.pos P t₁=0 ∨ T.pos R t₁=0) → T.pos Q t₂=0 → False by
    rcases hx with rfl | rfl
    · exact left S h rfl rfl hfirst hQ
    · apply left S.reflect h.reflect rfl rfl
      · rcases hfirst with hp | hr
        · left; change S.L - S.pos P t₁ = 0; rw [hp,sub_self]
        · right; change S.L - S.pos R t₁ = 0; rw [hr,sub_self]
      · change S.L - S.pos Q t₂ = 0; rw [hQ,sub_self]
  intro T hp hlen he hfirst0 hQ0
  have pos (i : Fin 3) : 0 < T.v i := he ▸ hv i
  have rq : T.v R ≤ T.v Q := he ▸ hRQ
  have qp : T.v Q ≤ T.v P := he ▸ hQP
  have gain : (T.v P+T.v Q+T.v R)/2 < T.L := by rwa [he,hlen]
  have rho : 0 ≤ T.L/(T.v P+T.v Q+T.v R) := div_nonneg (T.L_nonneg P) (by linarith [pos P,pos Q,pos R])
  have tP : 0 ≤ T.L/T.v P := div_nonneg (T.L_nonneg P) (pos P).le
  have st : 3+T.L/T.v P ≤ t₁ := by rwa [he,hlen]
  have enP : t₁+T.L/T.v P+3*(T.L/(T.v P+T.v Q+T.v R)) ≤ H := by rwa [he,hlen]
  have enR : t₂+3*(T.L/(T.v P+T.v Q+T.v R)) ≤ H := by rwa [he,hlen]
  rcases hfirst0 with hP0 | hR0
  · rcases le_total (2*T.v Q+T.v R) (T.v P) with hI | hII
    · exact caseI_through T hp pos P Q R hPQ hPR hQR rq qp gain hI t₁ t₂ (by linarith) h12 h21 hP0 hQ0 (by linarith)
    · exact caseII_through T hp pos P Q R hPQ hPR hQR rq qp gain hII t₁ t₂ (by linarith) h12 h21 hP0 hQ0 (by linarith)
  · exact lemma7_core_rev_through T hp pos P Q R hPQ hPR hQR rq qp gain t₂ t₁ (by linarith) h12 h21 hQ0 hR0 (by linarith)

end Patrolling
