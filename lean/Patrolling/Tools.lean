import Patrolling.Model
import Patrolling.SingleAgentHorizon

namespace Patrolling

theorem one_agent (S : Schedule 1) (h : Patrols S) (hL : 0 ≤ S.L) : S.L ≤ S.v 0 / 2 := by
  obtain ⟨i, t₁, ht₁, hx₁⟩ := h S.L ⟨hL, le_refl _⟩ 2 (by norm_num)
  obtain ⟨j, t₀, ht₀, hx₀⟩ := h 0 ⟨le_refl _, hL⟩ (t₁ + 1 / 2) (by linarith [ht₁.1])
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi; subst hj
  have hd : |t₀ - t₁| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [ht₀.1, ht₀.2]
  have hsp := S.speed 0 t₀ t₁
  rw [hx₀, hx₁, zero_sub, abs_neg, abs_of_nonneg hL] at hsp
  have hv : 0 ≤ S.v 0 := by
    have := S.speed 0 0 1
    have h0 : (0 : ℝ) ≤ |S.pos 0 0 - S.pos 0 1| := abs_nonneg _
    norm_num at this
    linarith
  calc S.L ≤ S.v 0 * |t₀ - t₁| := hsp
    _ ≤ S.v 0 * (1 / 2) := mul_le_mul_of_nonneg_left hd hv
    _ = S.v 0 / 2 := by ring

theorem Schedule.v_nonneg {k : ℕ} (S : Schedule k) (i : Fin k) : 0 ≤ S.v i := by
  have := S.speed i 0 1
  have h0 : (0 : ℝ) ≤ |S.pos i 0 - S.pos i 1| := abs_nonneg _
  norm_num at this
  linarith

theorem Schedule.L_nonneg {k : ℕ} (S : Schedule k) (i : Fin k) : 0 ≤ S.L :=
  (S.inside i 0).1.trans (S.inside i 0).2

def Schedule.reflect {k : ℕ} (S : Schedule k) : Schedule k where
  L := S.L
  v := S.v
  pos i t := S.L - S.pos i t
  speed i s t := by
    have := S.speed i s t
    rw [show S.L - S.pos i s - (S.L - S.pos i t) = -(S.pos i s - S.pos i t) by ring, abs_neg]
    exact this
  inside i t := by
    have := S.inside i t
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem Patrols.reflect {k : ℕ} {S : Schedule k} (h : Patrols S) : Patrols S.reflect := by
  intro x hx T hT
  have hx0 : 0 ≤ x := hx.1
  have hxL : x ≤ S.L := hx.2
  have hx' : S.L - x ∈ Set.Icc 0 S.L := ⟨by linarith, by linarith⟩
  obtain ⟨i, t, ht, hp⟩ := h (S.L - x) hx' T hT
  exact ⟨i, t, ht, by simp only [Schedule.reflect]; linarith⟩

theorem Schedule.far {k : ℕ} (S : Schedule k) (i : Fin k) {t₀ t r x : ℝ} (hr : |t - t₀| ≤ r)
    (hfar : S.v i * r < |x - S.pos i t₀|) : S.pos i t ≠ x := by
  intro hx
  have := S.speed i t t₀
  rw [hx] at this
  have := mul_le_mul_of_nonneg_left hr (S.v_nonneg i)
  linarith

theorem fin2_cases (s f i : Fin 2) (h : s ≠ f) : i = s ∨ i = f := by
  fin_cases s <;> fin_cases f <;> fin_cases i <;> simp_all

def PatrolsThrough {k : ℕ} (S : Schedule k) (U : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 S.L, ∀ T ∈ Set.Icc 1 U, ∃ i, ∃ t ∈ Set.Ico (T - 1) T, S.pos i t = x

theorem Patrols.through {k : ℕ} {S : Schedule k} (h : Patrols S) (U : ℝ) : PatrolsThrough S U :=
  fun x hx T hT => h x hx T hT.1

theorem PatrolsThrough.reflect {k : ℕ} {S : Schedule k} {U : ℝ} (h : PatrolsThrough S U) :
    PatrolsThrough S.reflect U := by
  intro x hx T hT
  change x ∈ Set.Icc 0 S.L at hx
  have hy : S.L - x ∈ Set.Icc 0 S.L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨i, t, ht, hi⟩ := h (S.L - x) hy T hT
  exact ⟨i, t, ht, by change S.L - S.pos i t = x; linarith⟩

def PatrolsThroughClosed {k : ℕ} (S : Schedule k) (U : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 S.L, ∀ T ∈ Set.Icc 1 U, ∃ i, ∃ t ∈ Set.Icc (T - 1) T, S.pos i t = x

theorem PatrolsThrough.closed {k : ℕ} {S : Schedule k} {U : ℝ} (h : PatrolsThrough S U) : PatrolsThroughClosed S U := by
  intro x hx T hT
  obtain ⟨i,t,ht,hp⟩ := h x hx T hT
  exact ⟨i,t,⟨ht.1,ht.2.le⟩,hp⟩

theorem PatrolsThroughClosed.reflect {k : ℕ} {S : Schedule k} {U : ℝ} (h : PatrolsThroughClosed S U) :
    PatrolsThroughClosed S.reflect U := by
  intro x hx T hT
  change x ∈ Set.Icc 0 S.L at hx
  have hy : S.L - x ∈ Set.Icc 0 S.L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨i,t,ht,hi⟩ := h (S.L-x) hy T hT
  exact ⟨i,t,ht,by change S.L-S.pos i t = x; linarith⟩

private theorem two_agents_end0_through (S : Schedule 2) {U : ℝ} (h : PatrolsThroughClosed S U) (s f : Fin 2) (hsf : s ≠ f)
    (hv : S.v s ≤ S.v f) (hL : (S.v s + S.v f) / 2 < S.L) (t₂ : ℝ) (ht₂ : 1 ≤ t₂) (hu : t₂ + 1 ≤ U)
    (hpos : S.pos s t₂ = 0) : False := by
  have hvs := S.v_nonneg s
  have hvf := S.v_nonneg f
  set g := S.L - (S.v s + S.v f) / 2 with hg
  have hg0 : 0 < g := by linarith
  set p := S.v s / 2 + g / 2 with hp
  have hp0 : 0 ≤ p := by positivity
  have hpL : p ≤ S.L := by linarith
  obtain ⟨i, t₁, ht₁, hi⟩ := h p ⟨hp0, hpL⟩ (t₂ + 1 / 2) ⟨by linarith, by linarith⟩
  have hi_ne : i ≠ s := by
    intro his
    subst his
    refine S.far i (t₀ := t₂) (r := 1 / 2) ?_ ?_ hi
    · rw [abs_le]; constructor <;> linarith [ht₁.1, ht₁.2]
    · rw [hpos, sub_zero, abs_of_nonneg hp0]; linarith
  have hif : i = f := (fin2_cases s f i hsf).resolve_left hi_ne
  subst hif
  obtain ⟨j, t, ht, hj⟩ := h S.L ⟨S.L_nonneg s, le_refl _⟩ (t₁ + 1 / 2)
    ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  rcases fin2_cases s i j hsf with hjs | hjf
  · subst hjs
    refine S.far j (t₀ := t₂) (r := 1) ?_ ?_ hj
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₁.1, ht₁.2]
    · rw [hpos, sub_zero, abs_of_nonneg (S.L_nonneg j)]; linarith
  · subst hjf
    refine S.far j (t₀ := t₁) (r := 1 / 2) ?_ ?_ hj
    · rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    · rw [hi, abs_of_nonneg (by linarith)]; linarith

theorem two_agents_through_time_closed (S : Schedule 2) {H : ℝ} (h : PatrolsThroughClosed S H)
    (hH : 3 ≤ H) (room : max (S.v 0) (S.v 1) * (4-H) ≤ (S.v 0 + S.v 1)/2) :
    S.L ≤ (S.v 0 + S.v 1) / 2 := by
  by_contra! hgain
  obtain ⟨s,f,hsf,hv⟩ : ∃ s f : Fin 2, s ≠ f ∧ S.v s ≤ S.v f := by
    rcases le_total (S.v 0) (S.v 1) with a | b
    · exact ⟨0,1,by decide,a⟩
    · exact ⟨1,0,by decide,b⟩
  have g : (S.v s + S.v f)/2 < S.L := by fin_cases s <;> fin_cases f <;> simp_all; linarith
  have fast : max (S.v 0) (S.v 1) = S.v f := by fin_cases s <;> fin_cases f <;> simp_all [max_def]
  have owner (i : Fin 2) (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) (H-1)) (hit : S.pos i t=0 ∨ S.pos i t=S.L) : i=f := by
    rcases fin2_cases s f i hsf with e | e
    · subst i
      exfalso
      rcases hit with left | right
      · exact two_agents_end0_through S h s f hsf hv g t ht.1 (by linarith [ht.2]) left
      · exact two_agents_end0_through S.reflect h.reflect s f hsf hv g t ht.1 (by linarith [ht.2])
          (show S.L-S.pos s t=0 by rw [right,sub_self])
    · exact e
  have ends (x : ℝ) (hx : x=0 ∨ x=S.L) (T : ℝ) (hT : T ∈ Set.Icc (1+1:ℝ) (H-1)) :
      ∃ t ∈ Set.Icc (T-1) T, S.pos f t=x := by
    have inside : x ∈ Set.Icc 0 S.L := by rcases hx with rfl | rfl <;> simp [S.L_nonneg f]
    obtain ⟨i,t,ht,he⟩ := h x inside T ⟨by linarith [hT.1],by linarith [hT.2]⟩
    have own := owner i t ⟨by linarith [ht.1,hT.1],ht.2.trans hT.2⟩ (he ▸ hx)
    exact ⟨t,ht,own ▸ he⟩
  have bound := one_agent_finite_span_closed (S.pos f) (S.v f) (S.v_nonneg _) (fun s t => S.speed f t s)
    1 (H-1) 0 S.L (by linarith) (by linarith [S.v_nonneg s]) (fun T hT => ⟨ends _ (Or.inl rfl) T hT, ends _ (Or.inr rfl) T hT⟩)
  rw [fast] at room
  linarith

theorem two_agents_through_seven_halves_closed (S : Schedule 2) (h : PatrolsThroughClosed S (7/2)) :
    S.L ≤ (S.v 0 + S.v 1) / 2 := by
  apply two_agents_through_time_closed S h (by norm_num)
  rw [show (4:ℝ)-7/2=1/2 by norm_num]
  rcases le_total (S.v 0) (S.v 1) with le | le
  · rw [max_eq_right le]; linarith [S.v_nonneg 0]
  · rw [max_eq_left le]; linarith [S.v_nonneg 1]

theorem two_agents_through_four_closed (S : Schedule 2) (h : PatrolsThroughClosed S 4) : S.L ≤ (S.v 0 + S.v 1) / 2 :=
  two_agents_through_seven_halves_closed S fun x hx T hT => h x hx T ⟨hT.1,by linarith [hT.2]⟩

theorem two_agents_through_four (S : Schedule 2) (h : PatrolsThrough S 4) : S.L ≤ (S.v 0 + S.v 1) / 2 :=
  two_agents_through_four_closed S h.closed

theorem two_agents (S : Schedule 2) (h : Patrols S) : S.L ≤ (S.v 0 + S.v 1) / 2 :=
  two_agents_through_four S (h.through 4)

def Schedule.shift {k : ℕ} (S : Schedule k) (t₀ : ℝ) : Schedule k where
  L := S.L
  v := S.v
  pos i t := S.pos i (t + t₀)
  speed i s t := by
    have := S.speed i (s + t₀) (t + t₀)
    rwa [show s + t₀ - (t + t₀) = s - t by ring] at this
  inside i t := S.inside i (t + t₀)

theorem Patrols.shift {k : ℕ} {S : Schedule k} (h : Patrols S) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Patrols (S.shift t₀) := by
  intro x hx T hT
  obtain ⟨i, t, ht, hp⟩ := h x hx (T + t₀) (by linarith)
  refine ⟨i, t - t₀, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  show S.pos i (t - t₀ + t₀) = x
  rw [sub_add_cancel]; exact hp

def Schedule.clip {k m : ℕ} (S : Schedule k) (e : Fin m → Fin k) (a : ℝ) (ha : a ≤ S.L) : Schedule m where
  L := S.L - a
  v j := S.v (e j)
  pos j t := max (S.pos (e j) t) a - a
  speed j s t := by
    have h := S.speed (e j) s t
    have : |max (S.pos (e j) s) a - a - (max (S.pos (e j) t) a - a)| ≤ |S.pos (e j) s - S.pos (e j) t| := by
      rw [show max (S.pos (e j) s) a - a - (max (S.pos (e j) t) a - a)
          = max (S.pos (e j) s) a - max (S.pos (e j) t) a by ring]
      exact abs_max_sub_max_le_abs _ _ _
    linarith
  inside j t := by
    have h := S.inside (e j) t
    constructor
    · have := le_max_right (S.pos (e j) t) a; linarith
    · have : max (S.pos (e j) t) a ≤ S.L := max_le h.2 ha
      linarith

theorem Patrols.clip {k m : ℕ} {S : Schedule k} (h : Patrols S) (e : Fin m → Fin k) {a : ℝ} (ha : a ≤ S.L)
    (ha0 : 0 ≤ a)
    (hothers : ∀ i t, 0 ≤ t → (∀ j, e j ≠ i) → S.pos i t < a) : Patrols (S.clip e a ha) := by
  intro x hx T hT
  have hx0 : 0 ≤ x := hx.1
  have hxL : x ≤ S.L - a := hx.2
  obtain ⟨i, t, ht, hp⟩ := h (x + a) ⟨by linarith, by linarith⟩ T hT
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨j, t, ht, ?_⟩
    show max (S.pos (e j) t) a - a = x
    rw [hp, max_eq_left (by linarith)]; ring
  · push Not at hi
    have := hothers i t (by linarith [ht.1]) hi
    linarith

open Finset in
theorem lemmaA_of {k : ℕ} (hk : ∀ S : Schedule k, Patrols S → S.L ≤ (∑ i, S.v i) / 2)
    (S : Schedule (k + 1)) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (i : Fin (k + 1)) (honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = i) : False := by
  have hvi := S.v_nonneg i
  have hsum : ∑ j, S.v j = S.v i + ∑ j : Fin k, S.v (i.succAbove j) := Fin.sum_univ_succAbove _ i
  set ε := (S.L - (∑ j, S.v j) / 2) / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hrest : 0 ≤ ∑ j : Fin k, S.v (i.succAbove j) :=
    Finset.sum_nonneg (fun j _ => S.v_nonneg _)
  set a := S.v i / 2 + ε with ha
  have haL : a ≤ S.L := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hstay : ∀ t, t₀ + 1 / 2 ≤ t → S.pos i t < a := by
    intro t ht
    obtain ⟨j, s, hs, hjs⟩ := h 0 ⟨le_refl _, S.L_nonneg i⟩ (t + 1 / 2) (by linarith)
    have hji := honly j s (by linarith [hs.1]) hjs
    subst hji
    have hsp := S.speed j t s
    rw [hjs, sub_zero, abs_of_nonneg (S.inside j t).1] at hsp
    have hd : |t - s| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    have := mul_le_mul_of_nonneg_left hd hvi
    linarith
  set S' := (S.shift (t₀ + 1 / 2)).clip i.succAbove a haL with hS'
  have hS'p : Patrols S' := by
    refine (h.shift (by linarith)).clip i.succAbove haL ha0 ?_
    intro j t ht hne
    have hji : j = i := by
      by_contra hji
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hji
      exact hne m hm
    subst hji
    exact hstay (t + (t₀ + 1 / 2)) (by linarith)
  have := hk S' hS'p
  have hL' : S'.L = S.L - a := rfl
  have hv' : ∑ j, S'.v j = ∑ j : Fin k, S.v (i.succAbove j) := rfl
  rw [hL', hv'] at this
  linarith

theorem lemmaA_three (S : Schedule 3) (h : Patrols S) (hL : (∑ i, S.v i) / 2 < S.L) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (i : Fin 3) (honly : ∀ j s, t₀ ≤ s → S.pos j s = 0 → j = i) : False :=
  lemmaA_of (fun S h => by rw [Fin.sum_univ_two]; exact two_agents S h) S h hL t₀ ht₀ i honly

theorem Schedule.continuous_pos {k : ℕ} (S : Schedule k) (i : Fin k) : Continuous (S.pos i) := by
  have hv := S.v_nonneg i
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (S.v i)) (fun s t => ?_)).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hv]
  exact S.speed i s t

theorem Schedule.isClosed_visits {k : ℕ} (S : Schedule k) (i : Fin k) (x : ℝ) :
    IsClosed {t | S.pos i t = x} :=
  isClosed_eq (S.continuous_pos i) continuous_const

theorem Schedule.first_visit {k : ℕ} (S : Schedule k) (i : Fin k) (x a b : ℝ)
    (hne : ∃ t ∈ Set.Icc a b, S.pos i t = x) :
    ∃ t ∈ Set.Icc a b, S.pos i t = x ∧ ∀ s ∈ Set.Icc a b, S.pos i s = x → t ≤ s := by
  set A := {t | S.pos i t = x} ∩ Set.Icc a b with hA
  have hcl : IsClosed A := (S.isClosed_visits i x).inter isClosed_Icc
  have hnA : A.Nonempty := by obtain ⟨t, ht, hx⟩ := hne; exact ⟨t, hx, ht⟩
  have hbdd : BddBelow A := ⟨a, fun t ht => ht.2.1⟩
  have hmem := hcl.csInf_mem hnA hbdd
  refine ⟨sInf A, hmem.2, hmem.1, fun s hs hsx => csInf_le hbdd ⟨hsx, hs⟩⟩

theorem Schedule.last_visit {k : ℕ} (S : Schedule k) (i : Fin k) (x a b : ℝ)
    (hne : ∃ t ∈ Set.Icc a b, S.pos i t = x) :
    ∃ t ∈ Set.Icc a b, S.pos i t = x ∧ ∀ s ∈ Set.Icc a b, S.pos i s = x → s ≤ t := by
  set A := {t | S.pos i t = x} ∩ Set.Icc a b with hA
  have hcl : IsClosed A := (S.isClosed_visits i x).inter isClosed_Icc
  have hnA : A.Nonempty := by obtain ⟨t, ht, hx⟩ := hne; exact ⟨t, hx, ht⟩
  have hbdd : BddAbove A := ⟨b, fun t ht => ht.2.2⟩
  have hmem := hcl.csSup_mem hnA hbdd
  refine ⟨sSup A, hmem.2, hmem.1, fun s hs hsx => le_csSup hbdd ⟨hsx, hs⟩⟩

theorem consecutive_between {k : ℕ} (S : Schedule k) (h : Patrols S) (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (a : Fin k)
    (t s₀ : ℝ) (ht0 : 0 ≤ t) (hs₀ : t ≤ s₀) (hat : S.pos a t = x) (hother : ∃ b, b ≠ a ∧ S.pos b s₀ = x) :
    ∃ ta tb : ℝ, ∃ b : Fin k, b ≠ a ∧ t ≤ ta ∧ ta ≤ tb ∧ tb ≤ s₀ ∧ tb ≤ ta + 1 ∧ S.pos a ta = x ∧
      S.pos b tb = x ∧ ∀ c u, ta < u → u < tb → S.pos c u ≠ x := by
  obtain ⟨b₀, hb₀, hb₀s⟩ := hother
  set B : Set ℝ := Set.Icc t s₀ ∩ ⋃ b : Fin k, {u | b ≠ a ∧ S.pos b u = x} with hB
  have hBcl : IsClosed B := by
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun b => ?_)
    by_cases hba : b ≠ a
    · simpa [hba] using S.isClosed_visits b x
    · simp [hba]
  have hBne : B.Nonempty := ⟨s₀, ⟨hs₀, le_refl _⟩, Set.mem_iUnion.2 ⟨b₀, hb₀, hb₀s⟩⟩
  have hBbdd : BddBelow B := ⟨t, fun u hu => hu.1.1⟩
  set tb := sInf B with htb
  have htbB : tb ∈ B := hBcl.csInf_mem hBne hBbdd
  obtain ⟨b, hba, hbtb⟩ := Set.mem_iUnion.1 htbB.2
  have htb_ge : t ≤ tb := htbB.1.1
  have htb_min : ∀ c u, c ≠ a → t ≤ u → u < tb → S.pos c u ≠ x := by
    intro c u hca htu hutb hcu
    have huB : u ∈ B := ⟨⟨htu, by linarith [htbB.1.2]⟩, Set.mem_iUnion.2 ⟨c, hca, hcu⟩⟩
    exact absurd (csInf_le hBbdd huB) (not_le.2 hutb)
  obtain ⟨ta, hta, hata, hta_max⟩ := S.last_visit a x t tb ⟨t, ⟨le_refl _, htb_ge⟩, hat⟩
  refine ⟨ta, tb, b, hba, hta.1, hta.2, htbB.1.2, ?_, hata, hbtb, ?_⟩
  ·
    by_contra hgap
    push Not at hgap
    obtain ⟨c, u, hu, hcu⟩ := h x hx tb (by linarith [hta.1])
    rcases eq_or_ne c a with rfl | hca
    · have := hta_max u ⟨by linarith [hu.1, hta.1], le_of_lt hu.2⟩ hcu
      linarith [hu.1]
    · exact htb_min c u hca (by linarith [hu.1, hta.1]) hu.2 hcu
  · intro c u htau hutb hcu
    rcases eq_or_ne c a with rfl | hca
    · have := hta_max u ⟨by linarith [hta.1], le_of_lt hutb⟩ hcu
      linarith
    · exact htb_min c u hca (by linarith [hta.1]) hutb hcu

theorem consecutive {k : ℕ} (S : Schedule k) (h : Patrols S) (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (a : Fin k)
    (t : ℝ) (ht0 : 0 ≤ t) (hat : S.pos a t = x) (hother : ∃ b, b ≠ a ∧ ∃ s, t ≤ s ∧ S.pos b s = x) :
    ∃ ta tb : ℝ, ∃ b : Fin k, b ≠ a ∧ t ≤ ta ∧ ta ≤ tb ∧ tb ≤ ta + 1 ∧ S.pos a ta = x ∧ S.pos b tb = x ∧
      ∀ c u, ta < u → u < tb → S.pos c u ≠ x := by
  obtain ⟨b, hba, s, hts, hbs⟩ := hother
  obtain ⟨ta, tb, b', hba', hta, hab, -, hgap, hxa, hxb, hquiet⟩ :=
    consecutive_between S h x hx a t s ht0 hts hat ⟨b, hba, hbs⟩
  exact ⟨ta, tb, b', hba', hta, hab, hgap, hxa, hxb, hquiet⟩

theorem Schedule.not_in_window {k : ℕ} (S : Schedule k) (i : Fin k) {t₀ T x : ℝ} (hv : 0 < S.v i)
    (h1 : S.v i * (T - t₀) ≤ |x - S.pos i t₀|) (h2 : S.v i * (t₀ - (T - 1)) < |x - S.pos i t₀|) :
    ∀ u ∈ Set.Ico (T - 1) T, S.pos i u ≠ x := by
  intro u hu hux
  have hsp := S.speed i u t₀
  rw [hux] at hsp
  rcases le_total t₀ u with htu | hut
  · rw [abs_of_nonneg (by linarith : 0 ≤ u - t₀)] at hsp
    have : S.v i * (u - t₀) < S.v i * (T - t₀) := mul_lt_mul_of_pos_left (by linarith [hu.2]) hv
    linarith
  · rw [abs_of_nonpos (by linarith : u - t₀ ≤ 0)] at hsp
    have : S.v i * (-(u - t₀)) ≤ S.v i * (t₀ - (T - 1)) := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hv.le
    linarith

theorem fin3_third (a b c : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (d : Fin 3) (hda : d ≠ a)
    (hdb : d ≠ b) : d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

theorem lemma6_core (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (X Y i : Fin 3) (hXY : X ≠ Y)
    (hiX : i ≠ X) (hiY : i ≠ Y) (hYX : S.v Y ≤ S.v X) (hL2 : (S.v X + S.v Y) / 2 < S.L) (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (hi : ∀ s, t₀ ≤ s → S.pos i s ≠ 0) (hXl : ∀ t, ∃ s, t ≤ s ∧ S.pos X s = 0)
    (hYl : ∀ t, ∃ s, t ≤ s ∧ S.pos Y s = 0) : ∃ s, t₀ ≤ s ∧ S.pos i s = S.L := by
  have hvX := hv X
  have hvY := hv Y
  have hL0 : 0 ≤ S.L := S.L_nonneg X
  obtain ⟨tX, htX, hXtX⟩ := hXl (t₀ + 1)
  obtain ⟨sY, hsY, hYsY⟩ := hYl tX
  obtain ⟨ta, tb, b, hbX, hta, hab, hba, hXa, hbb, hnone⟩ :=
    consecutive S h 0 ⟨le_refl _, hL0⟩ X tX (by linarith) hXtX ⟨Y, hXY.symm, sY, hsY, hYsY⟩
  have hbY : b = Y := by
    have hbi : b ≠ i := by
      rintro rfl
      exact hi tb (by linarith) hbb
    exact fin3_third X i Y hiX.symm hXY.symm (Ne.symm hiY) b hbX hbi
  subst hbY
  set q := S.L / S.v X with hq
  have hqX : S.v X * q = S.L := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := div_nonneg hL0 hvX.le
  obtain ⟨c, u, hu, hcu⟩ := h S.L ⟨hL0, le_refl _⟩ (ta + q) (by linarith)
  have hcX : c ≠ X := by
    rintro rfl
    refine S.not_in_window c hvX (t₀ := ta) (T := ta + q) (x := S.L) ?_ ?_ u hu hcu
    · rw [hXa, sub_zero, abs_of_nonneg hL0]; nlinarith
    · rw [hXa, sub_zero, abs_of_nonneg hL0]; nlinarith
  have hcY : c ≠ b := by
    rintro rfl
    refine S.not_in_window c hvY (t₀ := tb) (T := ta + q) (x := S.L) ?_ ?_ u hu hcu
    · rw [hbb, sub_zero, abs_of_nonneg hL0]
      have : S.v c * (ta + q - tb) ≤ S.v c * q := mul_le_mul_of_nonneg_left (by linarith) hvY.le
      have : S.v c * q ≤ S.v X * q := mul_le_mul_of_nonneg_right hYX hq0
      linarith
    · rw [hbb, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v c * (tb - (ta + q - 1)) ≤ S.v c * (2 - q) := mul_le_mul_of_nonneg_left (by linarith) hvY.le
      have h2 : 2 * S.v X * S.v c < S.L * (S.v X + S.v c) := by nlinarith [sq_nonneg (S.v X - S.v c)]
      have h3 : S.v X * (S.v c * (2 - q)) < S.v X * S.L := by
        have : S.v X * (S.v c * (2 - q)) = 2 * S.v X * S.v c - S.v c * (S.v X * q) := by ring
        rw [this, hqX]; nlinarith
      have h4 : S.v c * (2 - q) < S.L := lt_of_mul_lt_mul_left h3 hvX.le
      linarith
  have hci : c = i := fin3_third X b i hXY (by exact hiX) (by exact hiY) c hcX hcY
  subst hci
  exact ⟨u, by linarith [hu.1], hcu⟩

theorem lemma6_end0 (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (hL : (∑ i, S.v i) / 2 < S.L)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (i : Fin 3) (hi : ∀ s, t₀ ≤ s → S.pos i s ≠ 0) :
    ∃ s, t₀ ≤ s ∧ S.pos i s = S.L := by
  obtain ⟨X, Y, hXY, hiX, hiY⟩ : ∃ X Y : Fin 3, X ≠ Y ∧ i ≠ X ∧ i ≠ Y := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  have hle3 : S.v X + S.v Y ≤ S.v 0 + S.v 1 + S.v 2 := by
    have h0 := (hv 0).le
    have h1 := (hv 1).le
    have h2 := (hv 2).le
    fin_cases X <;> fin_cases Y <;> simp at hXY ⊢ <;> linarith
  have hsum2 : (S.v X + S.v Y) / 2 < S.L := by
    rw [Fin.sum_univ_three] at hL
    linarith
  have hlate : ∀ A B : Fin 3, A ≠ B → i ≠ A → i ≠ B → ∀ t, ∃ s, t ≤ s ∧ S.pos A s = 0 := by
    intro A B hAB hiA hiB t
    by_contra hno
    push Not at hno
    refine lemmaA_three S h hL (max t t₀) (le_max_of_le_right ht₀) B ?_
    intro j s hs hjs
    by_contra hjB
    rcases eq_or_ne j i with rfl | hji
    · exact hi s (le_trans (le_max_right _ _) hs) hjs
    · have hjA : j = A := fin3_third i B A hiB (Ne.symm hiA) hAB j hji hjB
      subst hjA
      exact hno s (le_trans (le_max_left _ _) hs) hjs
  rcases le_total (S.v Y) (S.v X) with hle | hle
  · exact lemma6_core S h hv X Y i hXY hiX hiY hle hsum2 t₀ ht₀ hi (hlate X Y hXY hiX hiY)
      (hlate Y X hXY.symm hiY hiX)
  · exact lemma6_core S h hv Y X i hXY.symm hiY hiX hle (by linarith) t₀ ht₀ hi (hlate Y X hXY.symm hiY hiX)
      (hlate X Y hXY hiX hiY)

theorem lemma7_core_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (t₂ t₃ : ℝ) (ht₂ : 2 ≤ t₂) (h23 : t₂ ≤ t₃) (h32 : t₃ ≤ t₂ + 1)
    (hQ : S.pos Q t₂ = 0) (hR : S.pos R t₃ = 0)
    (hend : t₂ + 3*(S.L/(S.v P+S.v Q+S.v R)) ≤ H) : False := by
  have hvP := hv P
  have hvQ := hv Q
  have hvR := hv R
  set sv := S.v P + S.v Q + S.v R with hsv
  have hsv0 : 0 < sv := by positivity
  set ρ := S.L / sv with hρ
  have hρs : sv * ρ = S.L := by rw [hρ]; field_simp
  have hρ2 : 1 / 2 < ρ := by
    rw [hρ, lt_div_iff₀ hsv0]; linarith
  set d := (S.v Q + S.v R) * ρ with hd
  have hd0 : 0 ≤ d := by positivity
  have hdL : d ≤ S.L := by nlinarith
  have hLd : S.L - d = S.v P * ρ := by rw [hd, ← hρs, hsv]; ring
  set a := d / S.v Q with ha
  have haQ : S.v Q * a = d := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := div_nonneg hd0 hvQ.le
  have haρ : a ≤ 2*ρ := by
    rw [ha, div_le_iff₀ hvQ]
    rw [hd]; nlinarith [mul_le_mul_of_nonneg_right hRQ (show 0 ≤ ρ by linarith)]
  change t₂ + 3*ρ ≤ H at hend
  have hL0 : 0 ≤ S.L := S.L_nonneg P
  obtain ⟨c, t₁, ht₁, hct₁⟩ := h d ⟨hd0, hdL⟩ (t₂ + a) ⟨by linarith, by linarith⟩
  have hcQ : c ≠ Q := by
    rintro rfl
    refine S.not_in_window c hvQ (t₀ := t₂) (T := t₂ + a) (x := d) ?_ ?_ t₁ ht₁ hct₁
    · rw [hQ, sub_zero, abs_of_nonneg hd0]; nlinarith
    · rw [hQ, sub_zero, abs_of_nonneg hd0]; nlinarith
  have hcR : c ≠ R := by
    rintro rfl
    refine S.not_in_window c hvR (t₀ := t₃) (T := t₂ + a) (x := d) ?_ ?_ t₁ ht₁ hct₁
    · rw [hR, sub_zero, abs_of_nonneg hd0]
      have : S.v c * (t₂ + a - t₃) ≤ S.v c * a := mul_le_mul_of_nonneg_left (by linarith) hvR.le
      have : S.v c * a ≤ S.v Q * a := mul_le_mul_of_nonneg_right hRQ ha0
      linarith
    · rw [hR, sub_zero, abs_of_nonneg hd0]
      have h1 : S.v c * (t₃ - (t₂ + a - 1)) ≤ S.v c * (2 - a) := mul_le_mul_of_nonneg_left (by linarith) hvR.le
      have h2 : S.v Q * (S.v c * (2 - a)) < S.v Q * d := by
        have : S.v Q * (S.v c * (2 - a)) = 2 * S.v Q * S.v c - S.v c * (S.v Q * a) := by ring
        rw [this, haQ, hd]
        have hsq := mul_lt_mul_of_pos_left hρ2 (by positivity : (0 : ℝ) < (S.v Q + S.v c) ^ 2)
        nlinarith [sq_nonneg (S.v Q - S.v c)]
      have h3 : S.v c * (2 - a) < d := lt_of_mul_lt_mul_left h2 hvQ.le
      linarith
  have hcP : c = P := fin3_third Q R P hQR hPQ hPR c hcQ hcR
  subst hcP
  obtain ⟨e, s, hs, hes⟩ := h S.L ⟨hL0, le_refl _⟩ (t₁ + ρ) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have heP : e ≠ c := by
    rintro rfl
    refine S.not_in_window e hvP (t₀ := t₁) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hct₁, abs_of_nonneg (by linarith), hLd]; nlinarith
    · rw [hct₁, abs_of_nonneg (by linarith), hLd]; nlinarith
  have heQ : e ≠ Q := by
    rintro rfl
    refine S.not_in_window e hvQ (t₀ := t₂) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hQ, sub_zero, abs_of_nonneg hL0]
      have : S.v e * (t₁ + ρ - t₂) ≤ S.v e * (a + ρ) := mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) hvQ.le
      nlinarith
    · rw [hQ, sub_zero, abs_of_nonneg hL0]
      have : S.v e * (t₂ - (t₁ + ρ - 1)) ≤ S.v e * (2 - a - ρ) :=
        mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hvQ.le
      nlinarith
  have heR : e ≠ R := by
    rintro rfl
    refine S.not_in_window e hvR (t₀ := t₃) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hR, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v e * (t₁ + ρ - t₃) ≤ S.v e * (a + ρ) := mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) hvR.le
      have h2 : S.v e * (a + ρ) ≤ S.v Q * (a + ρ) := mul_le_mul_of_nonneg_right hRQ (by linarith)
      nlinarith
    · rw [hR, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v e * (t₃ - (t₁ + ρ - 1)) ≤ S.v e * (3 - a - ρ) :=
        mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hvR.le
      have h2 : S.v Q * (S.v e * (3 - a - ρ)) < S.v Q * S.L := by
        have : S.v Q * (S.v e * (3 - a - ρ)) = 3 * S.v Q * S.v e - S.v e * (S.v Q * a) - S.v Q * S.v e * ρ := by
          ring
        rw [this, haQ, hd, ← hρs, hsv]
        nlinarith [sq_nonneg (S.v Q - S.v e), mul_pos hvQ hvR, mul_pos hvP hvQ]
      have h3 : S.v e * (3 - a - ρ) < S.L := lt_of_mul_lt_mul_left h2 hvQ.le
      linarith
  exact heR (fin3_third c Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ)

set_option maxHeartbeats 1000000 in
theorem lemma7_core_rev_through (S : Schedule 3) {H : ℝ} (h : PatrolsThrough S H) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (t₂ t₃ : ℝ) (ht₃ : 2 ≤ t₃) (h32 : t₃ ≤ t₂) (h23 : t₂ ≤ t₃ + 1)
    (hQ : S.pos Q t₂ = 0) (hR : S.pos R t₃ = 0)
    (hend : t₂ + 3*(S.L/(S.v P+S.v Q+S.v R)) ≤ H) : False := by
  have hvP := hv P
  have hvQ := hv Q
  have hvR := hv R
  set sv := S.v P + S.v Q + S.v R with hsv
  have hsv0 : 0 < sv := by positivity
  set ρ := S.L / sv with hρ
  have hρs : sv * ρ = S.L := by rw [hρ]; field_simp
  have hρ2 : 1 / 2 < ρ := by
    rw [hρ, lt_div_iff₀ hsv0]; linarith
  set d := (S.v Q + S.v R) * ρ with hd
  have hd0 : 0 ≤ d := by positivity
  have hdL : d ≤ S.L := by nlinarith
  have hLd : S.L - d = S.v P * ρ := by rw [hd, ← hρs, hsv]; ring
  set a := d / S.v Q with ha
  have haQ : S.v Q * a = d := by rw [ha]; field_simp
  have ha0 : 0 ≤ a := div_nonneg hd0 hvQ.le
  have haρ : a ≤ 2*ρ := by
    rw [ha, div_le_iff₀ hvQ]
    rw [hd]; nlinarith [mul_le_mul_of_nonneg_right hRQ (show 0 ≤ ρ by linarith)]
  change t₂ + 3*ρ ≤ H at hend
  set b := d / S.v R with hb
  have hbR : S.v R * b = d := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := div_nonneg hd0 hvR.le
  have hL0 : 0 ≤ S.L := S.L_nonneg P
  have hdpos : (S.v Q + S.v R) / 2 < d := by
    have := mul_lt_mul_of_pos_left hρ2 (by positivity : (0 : ℝ) < S.v Q + S.v R)
    rw [hd]; linarith
  set T := min (t₂ + a) (t₃ + b) with hT
  have hTa : T ≤ t₂ + a := min_le_left _ _
  have hTb : T ≤ t₃ + b := min_le_right _ _
  have hT1 : 1 ≤ T := by
    rw [hT]; exact le_min (by linarith) (by linarith)
  have hT2 : 2 ≤ T := by
    rw [hT]; exact le_min (by linarith) (by linarith)
  obtain ⟨c, t₁, ht₁, hct₁⟩ := h d ⟨hd0, hdL⟩ T ⟨hT1, by linarith⟩
  have hcQ : c ≠ Q := by
    rintro rfl
    refine S.not_in_window c hvQ (t₀ := t₂) (T := T) (x := d) ?_ ?_ t₁ ht₁ hct₁
    · rw [hQ, sub_zero, abs_of_nonneg hd0]
      have : S.v c * (T - t₂) ≤ S.v c * a := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
      linarith
    · rw [hQ, sub_zero, abs_of_nonneg hd0]
      rcases le_total (t₂ + a) (t₃ + b) with hab | hab
      · have hTe : T = t₂ + a := min_eq_left hab
        rw [hTe]; nlinarith
      · have hTe : T = t₃ + b := min_eq_right hab
        rw [hTe]
        have h1 : S.v c * (t₂ - (t₃ + b - 1)) ≤ S.v c * (2 - b) := mul_le_mul_of_nonneg_left (by linarith) hvQ.le
        have h2 : S.v R * (S.v c * (2 - b)) < S.v R * d := by
          have : S.v R * (S.v c * (2 - b)) = 2 * S.v R * S.v c - S.v c * (S.v R * b) := by ring
          rw [this, hbR]
          nlinarith [sq_nonneg (S.v R - S.v c)]
        have h3 : S.v c * (2 - b) < d := lt_of_mul_lt_mul_left h2 hvR.le
        linarith
  have hcR : c ≠ R := by
    rintro rfl
    refine S.not_in_window c hvR (t₀ := t₃) (T := T) (x := d) ?_ ?_ t₁ ht₁ hct₁
    · rw [hR, sub_zero, abs_of_nonneg hd0]
      have : S.v c * (T - t₃) ≤ S.v c * b := mul_le_mul_of_nonneg_left (by linarith) hvR.le
      linarith
    · rw [hR, sub_zero, abs_of_nonneg hd0]
      rcases le_total (t₂ + a) (t₃ + b) with hab | hab
      · have hTe : T = t₂ + a := min_eq_left hab
        rw [hTe]
        have : S.v c * (t₃ - (t₂ + a - 1)) ≤ S.v c * 1 := mul_le_mul_of_nonneg_left (by linarith) hvR.le
        linarith
      · have hTe : T = t₃ + b := min_eq_right hab
        rw [hTe]; nlinarith
  have hcP : c = P := fin3_third Q R P hQR hPQ hPR c hcQ hcR
  subst hcP
  obtain ⟨e, s, hs, hes⟩ := h S.L ⟨hL0, le_refl _⟩ (t₁ + ρ) ⟨by linarith [ht₁.1, hT2], by linarith [ht₁.2]⟩
  have heP : e ≠ c := by
    rintro rfl
    refine S.not_in_window e hvP (t₀ := t₁) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hct₁, abs_of_nonneg (by linarith), hLd]; nlinarith
    · rw [hct₁, abs_of_nonneg (by linarith), hLd]; nlinarith
  have heQ : e ≠ Q := by
    rintro rfl
    refine S.not_in_window e hvQ (t₀ := t₂) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hQ, sub_zero, abs_of_nonneg hL0]
      have : S.v e * (t₁ + ρ - t₂) ≤ S.v e * (a + ρ) := mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) hvQ.le
      nlinarith
    · rw [hQ, sub_zero, abs_of_nonneg hL0]
      rcases le_total (t₂ + a) (t₃ + b) with hab | hab
      · have hTe : T = t₂ + a := min_eq_left hab
        have : S.v e * (t₂ - (t₁ + ρ - 1)) ≤ S.v e * (2 - a - ρ) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hvQ.le
        nlinarith
      · have hTe : T = t₃ + b := min_eq_right hab
        have h1 : S.v e * (t₂ - (t₁ + ρ - 1)) ≤ S.v e * (3 - b - ρ) :=
          mul_le_mul_of_nonneg_left (by linarith [ht₁.1]) hvQ.le
        have h2 : S.v R * (S.v e * (3 - b - ρ)) < S.v R * S.L := by
          have : S.v R * (S.v e * (3 - b - ρ)) = 3 * S.v R * S.v e - S.v e * (S.v R * b) - S.v R * S.v e * ρ := by
            ring
          rw [this, hbR, hd, ← hρs, hsv]
          nlinarith [sq_nonneg (S.v e - S.v R), mul_pos hvQ hvR, mul_pos hvP hvR]
        have h3 : S.v e * (3 - b - ρ) < S.L := lt_of_mul_lt_mul_left h2 hvR.le
        linarith
  have heR : e ≠ R := by
    rintro rfl
    have ht1T : t₁ < T := ht₁.2
    have ht1lo : T - 1 ≤ t₁ := ht₁.1
    refine S.not_in_window e hvR (t₀ := t₃) (T := t₁ + ρ) (x := S.L) ?_ ?_ s hs hes
    · rw [hR, sub_zero, abs_of_nonneg hL0]
      have h1 : S.v e * (t₁ + ρ - t₃) ≤ S.v e * (b + ρ) := mul_le_mul_of_nonneg_left (by linarith) hvR.le
      have h2 : S.v e * (b + ρ) = d + S.v e * ρ := by rw [mul_add, hbR]
      have h3 : S.v e * ρ ≤ S.v c * ρ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    · rw [hR, sub_zero, abs_of_nonneg hL0]
      have hT3 : t₃ ≤ T := le_min (by linarith) (by linarith)
      have h1 : S.v e * (t₃ - (t₁ + ρ - 1)) ≤ S.v e * (2 - ρ) := mul_le_mul_of_nonneg_left (by linarith) hvR.le
      have hk := mul_lt_mul_of_pos_left hρ2 (show (0 : ℝ) < sv + S.v e by positivity)
      have e1 : (sv + S.v e) * ρ = S.L + S.v e * ρ := by rw [add_mul, hρs]
      have e2 : S.v e * (2 - ρ) = 2 * S.v e - S.v e * ρ := by ring
      linarith
  exact heR (fin3_third c Q R hPQ (Ne.symm hPR) (Ne.symm hQR) e heP heQ)

theorem lemma7_core_rev (S : Schedule 3) (h : Patrols S) (hv : ∀ i, 0 < S.v i) (P Q R : Fin 3) (hPQ : P ≠ Q)
    (hPR : P ≠ R) (hQR : Q ≠ R) (hRQ : S.v R ≤ S.v Q) (hQP : S.v Q ≤ S.v P)
    (hL : (S.v P + S.v Q + S.v R) / 2 < S.L) (t₂ t₃ : ℝ) (ht₃ : 2 ≤ t₃) (h32 : t₃ ≤ t₂) (h23 : t₂ ≤ t₃ + 1)
    (hQ : S.pos Q t₂ = 0) (hR : S.pos R t₃ = 0) : False :=
  lemma7_core_rev_through S (h.through _) hv P Q R hPQ hPR hQR hRQ hQP hL t₂ t₃ ht₃ h32 h23 hQ hR le_rfl

theorem arrival {k : ℕ} (S : Schedule k) (h : Patrols S) (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (Q : Fin k)
    (s₀ t : ℝ) (hs₀ : 1 ≤ s₀) (hst : s₀ ≤ t) (hQt : S.pos Q t = x) (hother : ∃ b, b ≠ Q ∧ S.pos b s₀ = x) :
    ∃ g f : ℝ, ∃ b : Fin k, b ≠ Q ∧ s₀ ≤ g ∧ g ≤ f ∧ f ≤ t ∧ f ≤ g + 1 ∧ S.pos b g = x ∧ S.pos Q f = x ∧
      ∀ c u, g < u → u < f → S.pos c u ≠ x := by
  obtain ⟨b₀, hb₀, hb₀s⟩ := hother
  obtain ⟨f, hf, hQf, hf_min⟩ := S.first_visit Q x s₀ t ⟨t, ⟨hst, le_refl _⟩, hQt⟩
  set B : Set ℝ := Set.Icc s₀ f ∩ ⋃ b : Fin k, {u | b ≠ Q ∧ S.pos b u = x} with hB
  have hBcl : IsClosed B := by
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun b => ?_)
    by_cases hbQ : b ≠ Q
    · simpa [hbQ] using S.isClosed_visits b x
    · simp [hbQ]
  have hBne : B.Nonempty := ⟨s₀, ⟨le_refl _, hf.1⟩, Set.mem_iUnion.2 ⟨b₀, hb₀, hb₀s⟩⟩
  have hBbdd : BddAbove B := ⟨f, fun u hu => hu.1.2⟩
  set g := sSup B with hg
  have hgB : g ∈ B := hBcl.csSup_mem hBne hBbdd
  obtain ⟨b, hbQ, hbg⟩ := Set.mem_iUnion.1 hgB.2
  have hg_max : ∀ c u, c ≠ Q → g < u → u ≤ f → S.pos c u ≠ x := by
    intro c u hcQ hgu huf hcu
    have huB : u ∈ B := ⟨⟨by linarith [hgB.1.1], huf⟩, Set.mem_iUnion.2 ⟨c, hcQ, hcu⟩⟩
    exact absurd (le_csSup hBbdd huB) (not_le.2 hgu)
  have hnone : ∀ c u, g < u → u < f → S.pos c u ≠ x := by
    intro c u hgu huf hcu
    rcases eq_or_ne c Q with rfl | hcQ
    · have := hf_min u ⟨by linarith [hgB.1.1], by linarith [hf.2]⟩ hcu
      linarith
    · exact hg_max c u hcQ hgu huf.le hcu
  refine ⟨g, f, b, hbQ, hgB.1.1, hgB.1.2, hf.2, ?_, hbg, hQf, hnone⟩
  by_contra hgap
  push Not at hgap
  obtain ⟨c, u, hu, hcu⟩ := h x hx f (by linarith [hf.1])
  exact hnone c u (by linarith [hu.1]) hu.2 hcu

end Patrolling
