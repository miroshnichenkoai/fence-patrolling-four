import Patrolling.Model

namespace Patrolling

open Set

structure Plan (k : ℕ) where
  unit : ℤ
  period : ℤ
  length : ℤ
  scale : ℤ
  speed : Fin k → ℤ
  path : Fin k → List (ℤ × ℤ)

structure Leg (k : ℕ) where
  agent : Fin k
  low : ℤ × ℤ
  high : ℤ × ℤ
  slope : ℤ

namespace Plan

variable {k : ℕ} (P : Plan k)

def Legal : Prop :=
  0 < P.unit ∧ 0 < P.period ∧ 0 < P.length ∧ 0 < P.scale ∧ ∀ i, 0 < P.speed i ∧
    (∀ p ∈ P.path i, 0 ≤ p.2 ∧ p.2 ≤ P.length) ∧
    ∀ p ∈ P.path i, ∀ q ∈ P.path i, p.2 - q.2 ≤ P.speed i * |p.1 - q.1| ∧
      p.2 - q.2 ≤ P.speed i * (P.period - |p.1 - q.1|)

instance : Decidable P.Legal := by unfold Legal; infer_instance

def leg (name : Fin k × ℕ) : Leg k :=
  let p := (P.path name.1)[name.2]!
  let q := (P.path name.1)[name.2 + 1]!
  let slope := P.scale * (q.1 - p.1) / (q.2 - p.2)
  if p.2 < q.2 then ⟨name.1, p, q, slope⟩ else ⟨name.1, q, p, slope⟩

def tick (e : Leg k) (x : ℤ) : ℤ := P.scale * e.low.1 + e.slope * (x - e.low.2)

def valid (a b : ℤ) (e : Leg k) : Bool :=
  decide (e.low ∈ P.path e.agent ∧ e.high ∈ P.path e.agent ∧ e.low.2 ≤ a ∧ b ≤ e.high.2 ∧
    P.tick e e.high.2 = P.scale * e.high.1 ∧ |P.speed e.agent * e.slope| = P.scale)

def gap (a b shift : ℤ) (e f : Leg k) : Bool :=
  decide (P.tick f a + P.scale * shift ≤ P.tick e a + P.scale * P.unit ∧
    P.tick f b + P.scale * shift ≤ P.tick e b + P.scale * P.unit)

def chain (a b : ℤ) (first prev : Leg k) : List (Leg k) → Bool
  | [] => P.gap a b P.period prev first
  | e :: es => P.gap a b 0 prev e && P.valid a b e && chain a b first e es

def strip (a b : ℤ) : List (Leg k) → Bool
  | [] => false
  | e :: es => P.valid a b e && P.chain a b e e es

def covers (a : ℤ) : List (ℤ × List (Fin k × ℕ)) → Bool
  | [] => decide (P.length ≤ a)
  | (b, names) :: rest => P.strip a b (names.map P.leg) && covers b rest

def check (strips : List (ℤ × List (Fin k × ℕ))) : Bool :=
  decide P.Legal && P.covers 0 strips

variable {P}

theorem compatible (ok : P.Legal) (i : Fin k) (p q : ℤ × ℤ) (hp : p ∈ P.path i) (hq : q ∈ P.path i) (z : ℤ) :
    (p.2 : ℝ) - q.2 ≤ P.speed i * |(q.1 : ℝ) - (p.1 + (z : ℝ) * P.period)| := by
  obtain ⟨_, period, _, _, agents⟩ := ok
  obtain ⟨speed, _, pairs⟩ := agents i
  obtain ⟨near, far⟩ := pairs p hp q hq
  suffices p.2 - q.2 ≤ P.speed i * |q.1 - (p.1 + z * P.period)| by exact_mod_cast this
  by_cases hz : z = 0
  · simpa [hz, abs_sub_comm p.1 q.1] using near
  refine far.trans (mul_le_mul_of_nonneg_left ?_ speed.le)
  have one : 1 ≤ |z| := Int.one_le_abs hz
  have lap : P.period ≤ |z * P.period| := by
    rw [abs_mul, abs_of_pos period]
    nlinarith
  have split := abs_sub_abs_le_abs_sub (z * P.period) (q.1 - p.1)
  have turn : |z * P.period - (q.1 - p.1)| = |q.1 - (p.1 + z * P.period)| := by
    rw [abs_sub_comm]
    congr 1
    ring
  rw [turn, abs_sub_comm q.1 p.1] at split
  linarith

def cones (P : Plan k) (i : Fin k) (t : ℝ) : Set ℝ :=
  {y | y = 0 ∨ ∃ p ∈ P.path i, ∃ z : ℤ, y = p.2 - P.speed i * |t - (p.1 + (z : ℝ) * P.period)|}

theorem speed_pos (ok : P.Legal) (i : Fin k) : (0 : ℝ) < P.speed i := by
  exact_mod_cast (ok.2.2.2.2 i).1

theorem upper (ok : P.Legal) (i : Fin k) (t y : ℝ) (hy : y ∈ P.cones i t) : y ≤ P.length := by
  rcases hy with rfl | ⟨p, hp, z, rfl⟩
  · exact_mod_cast ok.2.2.1.le
  exact (sub_le_self _ (mul_nonneg (speed_pos ok i).le (abs_nonneg _))).trans
    (by exact_mod_cast ((ok.2.2.2.2 i).2.1 p hp).2)

theorem bounded (ok : P.Legal) (i : Fin k) (t : ℝ) : BddAbove (P.cones i t) :=
  ⟨P.length, fun y hy => upper ok i t y hy⟩

noncomputable def track (P : Plan k) (i : Fin k) (t : ℝ) : ℝ := sSup (P.cones i t)

theorem inside (ok : P.Legal) (i : Fin k) (t : ℝ) : P.track i t ∈ Icc 0 (P.length : ℝ) :=
  ⟨le_csSup (bounded ok i t) (Or.inl rfl), csSup_le ⟨0, Or.inl rfl⟩ (upper ok i t)⟩

theorem at_vertex (ok : P.Legal) (i : Fin k) (p : ℤ × ℤ) (hp : p ∈ P.path i) : P.track i p.1 = p.2 := by
  apply le_antisymm
  · apply csSup_le ⟨0, Or.inl rfl⟩
    rintro y (rfl | ⟨q, hq, z, rfl⟩)
    · exact_mod_cast ((ok.2.2.2.2 i).2.1 p hp).1
    exact sub_le_comm.mp (compatible ok i q p hq hp z)
  · exact le_csSup (bounded ok i _) (Or.inr ⟨p, hp, 0, by simp⟩)

theorem lipschitz (ok : P.Legal) (i : Fin k) (s t : ℝ) : |P.track i s - P.track i t| ≤ P.speed i * |s - t| := by
  have v := (speed_pos ok i).le
  have one (a b : ℝ) : P.track i a ≤ P.track i b + P.speed i * |a - b| := by
    apply csSup_le ⟨0, Or.inl rfl⟩
    rintro y (rfl | ⟨p, hp, z, rfl⟩)
    · exact add_nonneg (inside ok i b).1 (mul_nonneg v (abs_nonneg _))
    have reach : (p.2 : ℝ) - P.speed i * |b - (p.1 + (z : ℝ) * P.period)| ≤ P.track i b :=
      le_csSup (bounded ok i b) (Or.inr ⟨p, hp, z, rfl⟩)
    have triangle := abs_sub_le b a (p.1 + (z : ℝ) * P.period)
    rw [abs_sub_comm b a] at triangle
    linarith [mul_le_mul_of_nonneg_left triangle v]
  have back := one t s
  rw [abs_sub_comm t s] at back
  exact abs_le.mpr ⟨by linarith, by linarith [one s t]⟩

theorem periodic (i : Fin k) (t : ℝ) (n : ℤ) : P.track i (t + n * P.period) = P.track i t := by
  suffices P.cones i (t + n * P.period) = P.cones i t from congrArg sSup this
  ext y
  constructor
  · rintro (rfl | ⟨p, hp, z, rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨p, hp, z - n, by push_cast; congr 3; ring⟩
  · rintro (rfl | ⟨p, hp, z, rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨p, hp, z + n, by push_cast; congr 3; ring⟩

noncomputable def line (P : Plan k) (e : Leg k) (x : ℝ) : ℝ := P.scale * e.low.1 + e.slope * (x - e.low.2)

noncomputable def time (P : Plan k) (e : Leg k) (x : ℝ) : ℝ := P.line e x / P.scale

theorem scale_pos (ok : P.Legal) : (0 : ℝ) < P.scale := by exact_mod_cast ok.2.2.2.1

theorem crossing (ok : P.Legal) (e : Leg k) (a b : ℤ) (x : ℝ) (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    (good : P.valid a b e = true) : P.track e.agent (P.time e x) = x := by
  obtain ⟨low, high, left, right, stop, rate⟩ := of_decide_eq_true good
  have s := scale_pos ok
  have v := speed_pos ok e.agent
  have xl : (e.low.2 : ℝ) ≤ x := le_trans (by exact_mod_cast left) ha
  have xr : x ≤ (e.high.2 : ℝ) := le_trans hb (by exact_mod_cast right)
  have start : P.time e e.low.2 = e.low.1 := by
    unfold time line
    field_simp
    ring
  have finish : P.time e e.high.2 = e.high.1 := by
    unfold tick at stop
    have real : (P.scale : ℝ) * e.low.1 + e.slope * ((e.high.2 : ℝ) - e.low.2) = P.scale * e.high.1 := by
      exact_mod_cast stop
    unfold time line
    rw [real]
    field_simp
  have pace : (P.speed e.agent : ℝ) * |(e.slope : ℝ)| = P.scale := by
    have real : |(P.speed e.agent : ℝ) * (e.slope : ℝ)| = P.scale := by exact_mod_cast rate
    rwa [abs_mul, abs_of_pos v] at real
  have dist (y : ℝ) : |P.track e.agent (P.time e x) - P.track e.agent (P.time e y)| ≤ |x - y| := by
    refine (lipschitz ok e.agent _ _).trans (le_of_eq ?_)
    have step : P.time e x - P.time e y = e.slope * (x - y) / P.scale := by
      unfold time line
      ring
    rw [step, abs_div, abs_mul, abs_of_pos s, ← mul_div_assoc, ← mul_assoc, pace]
    field_simp
  have dl := dist e.low.2
  have dr := dist e.high.2
  rw [start, at_vertex ok _ _ low, abs_of_nonneg (sub_nonneg.mpr xl)] at dl
  rw [finish, at_vertex ok _ _ high, abs_of_nonpos (sub_nonpos.mpr xr)] at dr
  linarith [(abs_le.mp dl).2, (abs_le.mp dr).1]

theorem gap_bound (ok : P.Legal) (e f : Leg k) (a b shift : ℤ) (x : ℝ) (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    (good : P.gap a b shift e f = true) : P.time f x + shift ≤ P.time e x + P.unit := by
  have s := scale_pos ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true good
  unfold tick at lo hi
  have low : P.line f a + P.scale * shift ≤ P.line e a + P.scale * P.unit := by
    unfold line
    exact_mod_cast lo
  have high : P.line f b + P.scale * shift ≤ P.line e b + P.scale * P.unit := by
    unfold line
    exact_mod_cast hi
  have both : P.line f x + P.scale * shift ≤ P.line e x + P.scale * P.unit := by
    unfold line at low high ⊢
    rcases le_total (e.slope : ℝ) (f.slope : ℝ) with h | h
    · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)]
    · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
  unfold time
  rw [div_add' _ _ _ s.ne', div_add' _ _ _ s.ne', div_le_div_iff_of_pos_right s]
  linarith

def Hit (P : Plan k) (x T : ℝ) : Prop := ∃ i t, t ∈ Ico (T - P.unit) T ∧ P.track i t = x

theorem walk (ok : P.Legal) (a b : ℤ) (x T : ℝ) (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (first : Leg k)
    (stop : T ≤ P.time first x + P.period) (prev : Leg k) (es : List (Leg k)) (valid : P.valid a b prev = true)
    (early : P.time prev x < T) (good : P.chain a b first prev es = true) : P.Hit x T := by
  induction es generalizing prev with
  | nil =>
    have g := gap_bound ok prev first a b P.period x ha hb good
    exact ⟨prev.agent, P.time prev x, ⟨by linarith, early⟩, crossing ok prev a b x ha hb valid⟩
  | cons e es ih =>
    simp only [chain, Bool.and_eq_true] at good
    rcases lt_or_ge (P.time e x) T with h | h
    · exact ih e good.1.2 h good.2
    have g := gap_bound ok prev e a b 0 x ha hb good.1.1
    push_cast at g
    exact ⟨prev.agent, P.time prev x, ⟨by linarith, early⟩, crossing ok prev a b x ha hb valid⟩

theorem strip_hit (ok : P.Legal) (a b : ℤ) (legs : List (Leg k)) (good : P.strip a b legs = true) (x T : ℝ)
    (ha : (a : ℝ) ≤ x) (hb : x ≤ b) : P.Hit x T := by
  cases legs with
  | nil => simp [strip] at good
  | cons e es =>
    simp only [strip, Bool.and_eq_true] at good
    have p : (0 : ℝ) < P.period := by exact_mod_cast ok.2.1
    obtain ⟨n, low, high⟩ : ∃ n : ℤ, P.time e x + n * P.period < T ∧ T ≤ P.time e x + n * P.period + P.period := by
      refine ⟨⌈(T - P.time e x) / P.period⌉ - 1, ?_, ?_⟩
      · have h := Int.ceil_lt_add_one ((T - P.time e x) / P.period)
        have : ((⌈(T - P.time e x) / P.period⌉ - 1 : ℤ) : ℝ) < (T - P.time e x) / P.period := by
          push_cast
          linarith
        rw [lt_div_iff₀ p] at this
        linarith
      · have h := Int.le_ceil ((T - P.time e x) / P.period)
        rw [div_le_iff₀ p] at h
        push_cast
        linarith
    obtain ⟨i, t, ht, hit⟩ := walk ok a b x (T - n * P.period) ha hb e (by linarith) e es good.1 (by linarith) good.2
    exact ⟨i, t + n * P.period, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by rw [periodic, hit]⟩

theorem covers_hit (ok : P.Legal) (strips : List (ℤ × List (Fin k × ℕ))) (a : ℤ) (good : P.covers a strips = true)
    (x T : ℝ) (ha : (a : ℝ) < x) (hb : x ≤ P.length) : P.Hit x T := by
  induction strips generalizing a with
  | nil =>
    have : (P.length : ℝ) ≤ a := by exact_mod_cast of_decide_eq_true good
    linarith
  | cons s rest ih =>
    simp only [covers, Bool.and_eq_true] at good
    rcases le_or_gt x (s.1 : ℝ) with h | h
    · exact strip_hit ok a s.1 _ good.1 x T ha.le h
    · exact ih s.1 good.2 h

theorem all_hit (ok : P.Legal) (strips : List (ℤ × List (Fin k × ℕ))) (good : P.covers 0 strips = true)
    (x T : ℝ) (ha : 0 ≤ x) (hb : x ≤ P.length) : P.Hit x T := by
  cases strips with
  | nil =>
    have : P.length ≤ 0 := of_decide_eq_true good
    exact absurd ok.2.2.1 (not_lt.mpr this)
  | cons s rest =>
    simp only [covers, Bool.and_eq_true] at good
    rcases le_or_gt x (s.1 : ℝ) with h | h
    · exact strip_hit ok 0 s.1 _ good.1 x T (by exact_mod_cast ha) h
    · exact covers_hit ok rest s.1 good.2 x T h hb

theorem sound (P : Plan k) (strips : List (ℤ × List (Fin k × ℕ))) (good : P.check strips = true) :
    ∃ S : Schedule k, (∀ i, S.v i = P.speed i) ∧ S.L = P.length / P.unit ∧
      (∀ i, Function.Periodic (S.pos i) (P.period / P.unit)) ∧ Patrols S := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨ok, cover⟩ := good
  have u : (0 : ℝ) < P.unit := by exact_mod_cast ok.1
  refine ⟨{ L := P.length / P.unit
            v := fun i => P.speed i
            pos := fun i t => P.track i (P.unit * t) / P.unit
            speed := ?_
            inside := ?_ }, fun _ => rfl, rfl, ?_, ?_⟩
  · intro i s t
    have h := lipschitz ok i (P.unit * s) (P.unit * t)
    rw [← mul_sub, abs_mul, abs_of_pos u] at h
    rw [← sub_div, abs_div, abs_of_pos u, div_le_iff₀ u]
    linarith
  · intro i t
    obtain ⟨lo, hi⟩ := inside ok i (P.unit * t)
    exact ⟨div_nonneg lo u.le, (div_le_div_iff_of_pos_right u).mpr hi⟩
  · intro i t
    have h := periodic (P := P) i (P.unit * t) 1
    show P.track i (P.unit * (t + P.period / P.unit)) / P.unit = P.track i (P.unit * t) / P.unit
    rw [← h]
    congr 2
    push_cast
    field_simp
  · intro x hx T _
    have hx1 : 0 ≤ x := hx.1
    have hx2 : x ≤ P.length / P.unit := hx.2
    rw [le_div_iff₀ u] at hx2
    obtain ⟨i, t, ht, h⟩ := all_hit ok strips cover (P.unit * x) (P.unit * T) (mul_nonneg u.le hx1) (by linarith)
    refine ⟨i, t / P.unit, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ u]
      linarith [ht.1]
    · rw [div_lt_iff₀ u]
      linarith [ht.2]
    · show P.track i (P.unit * (t / P.unit)) / P.unit = x
      rw [mul_div_cancel₀ t u.ne', h]
      field_simp

end Plan

end Patrolling
