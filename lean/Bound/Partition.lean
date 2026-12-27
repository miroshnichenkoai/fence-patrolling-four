import Bound.Points

namespace Patrolling

noncomputable def tri (t : ℝ) : ℝ := |t - round t|

theorem tri_nonneg (t : ℝ) : 0 ≤ tri t := abs_nonneg _

theorem tri_le_half (t : ℝ) : tri t ≤ 1 / 2 := abs_sub_round t

theorem tri_le (t : ℝ) (z : ℤ) : tri t ≤ |t - z| := round_le t z

theorem tri_lip (s t : ℝ) : |tri s - tri t| ≤ |s - t| := by
  have h1 : tri t ≤ |t - s| + tri s := le_trans (tri_le t (round s)) (abs_sub_le t s (round s))
  have h2 : tri s ≤ |s - t| + tri t := le_trans (tri_le s (round t)) (abs_sub_le s t (round t))
  rw [abs_sub_comm t s] at h1
  rw [abs_le]
  constructor <;> linarith

theorem tri_int_add (n : ℤ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) : tri ((n : ℝ) + q) = q := by
  apply le_antisymm
  · have h := tri_le ((n : ℝ) + q) n
    rwa [add_sub_cancel_left, abs_of_nonneg h0] at h
  · show q ≤ |(n : ℝ) + q - round ((n : ℝ) + q)|
    rcases lt_trichotomy (round ((n : ℝ) + q)) n with hlt | heq | hgt
    · have h2 : ((round ((n : ℝ) + q) : ℤ) : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [heq, add_sub_cancel_left, abs_of_nonneg h0]
    · have h2 : (n : ℝ) + 1 ≤ round ((n : ℝ) + q) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      rw [abs_of_nonpos (by linarith)]
      linarith

theorem zig_speed (o v : ℝ) (hv : 0 ≤ v) (s t : ℝ) : |o + v * tri s - (o + v * tri t)| ≤ v * |s - t| := by
  rw [show o + v * tri s - (o + v * tri t) = v * (tri s - tri t) by ring, abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (tri_lip s t) hv

theorem zig_inside (o v : ℝ) (hv : 0 ≤ v) (t : ℝ) : o ≤ o + v * tri t ∧ o + v * tri t ≤ o + v / 2 := by
  have a := mul_nonneg hv (tri_nonneg t)
  have b := mul_le_mul_of_nonneg_left (tri_le_half t) hv
  constructor <;> linarith

theorem zig_cover (o v : ℝ) (hv : 0 < v) {x : ℝ} (hlo : o ≤ x) (hhi : x ≤ o + v / 2) (T : ℝ) :
    ∃ t ∈ Set.Ico (T - 1) T, o + v * tri t = x := by
  have hq0 : 0 ≤ (x - o) / v := div_nonneg (by linarith) hv.le
  have hq1 : (x - o) / v ≤ 1 / 2 := by rw [div_le_iff₀ hv]; linarith
  refine ⟨(⌈T - 1 - (x - o) / v⌉ : ℤ) + (x - o) / v, ⟨?_, ?_⟩, ?_⟩
  · have := Int.le_ceil (T - 1 - (x - o) / v); linarith
  · have := Int.ceil_lt_add_one (T - 1 - (x - o) / v); linarith
  · rw [tri_int_add _ hq0 hq1, mul_div_cancel₀ _ hv.ne']
    ring

private theorem zig_cover_nonnegative (o v : ℝ) (hv : 0 ≤ v) {x : ℝ} (hlo : o ≤ x) (hhi : x ≤ o+v/2) (T : ℝ) :
    ∃ t ∈ Set.Ico (T-1) T, o+v*tri t=x := by
  rcases hv.eq_or_lt with hz | hp
  · subst v
    exact ⟨T-1,⟨le_rfl,by linarith⟩,by simp at hhi ⊢; exact le_antisymm hlo hhi⟩
  · exact zig_cover o v hp hlo hhi T

noncomputable def part (v0 v1 v2 v3 : ℝ) (h0 : 0 ≤ v0) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) (h3 : 0 ≤ v3) : Schedule 4 where
  L := (v0 + v1 + v2 + v3) / 2
  v := ![v0, v1, v2, v3]
  pos i t := ![0, v0 / 2, (v0 + v1) / 2, (v0 + v1 + v2) / 2] i + ![v0, v1, v2, v3] i * tri t
  speed i s t := by
    refine zig_speed _ _ ?_ s t
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  inside i t := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · have := zig_inside 0 v0 h0 t
      show 0 + v0 * tri t ∈ Set.Icc 0 ((v0 + v1 + v2 + v3) / 2)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := zig_inside (v0 / 2) v1 h1 t
      show v0 / 2 + v1 * tri t ∈ Set.Icc 0 ((v0 + v1 + v2 + v3) / 2)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := zig_inside ((v0 + v1) / 2) v2 h2 t
      show (v0 + v1) / 2 + v2 * tri t ∈ Set.Icc 0 ((v0 + v1 + v2 + v3) / 2)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := zig_inside ((v0 + v1 + v2) / 2) v3 h3 t
      show (v0 + v1 + v2) / 2 + v3 * tri t ∈ Set.Icc 0 ((v0 + v1 + v2 + v3) / 2)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem part_patrols_nonnegative (v0 v1 v2 v3 : ℝ) (h0 : 0 ≤ v0) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) (h3 : 0 ≤ v3) :
    Patrols (part v0 v1 v2 v3 h0 h1 h2 h3) := by
  intro x hx T _
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ (v0 + v1 + v2 + v3) / 2 := hx.2
  rcases le_total x (v0 / 2) with c1 | c1
  · obtain ⟨t, ht, hp⟩ := zig_cover_nonnegative 0 v0 h0 hx0 (by linarith) T
    exact ⟨0, t, ht, hp⟩
  rcases le_total x ((v0 + v1) / 2) with c2 | c2
  · obtain ⟨t, ht, hp⟩ := zig_cover_nonnegative (v0 / 2) v1 h1 c1 (by linarith) T
    exact ⟨1, t, ht, hp⟩
  rcases le_total x ((v0 + v1 + v2) / 2) with c3 | c3
  · obtain ⟨t, ht, hp⟩ := zig_cover_nonnegative ((v0 + v1) / 2) v2 h2 c2 (by linarith) T
    exact ⟨2, t, ht, hp⟩
  · obtain ⟨t, ht, hp⟩ := zig_cover_nonnegative ((v0 + v1 + v2) / 2) v3 h3 c3 (by linarith) T
    exact ⟨3, t, ht, hp⟩

theorem part_patrols (v0 v1 v2 v3 : ℝ) (h0 : 0 < v0) (h1 : 0 < v1) (h2 : 0 < v2) (h3 : 0 < v3) :
    Patrols (part v0 v1 v2 v3 h0.le h1.le h2.le h3.le) :=
  part_patrols_nonnegative v0 v1 v2 v3 h0.le h1.le h2.le h3.le

theorem partition_attains_nonnegative (v : Fin 4 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ S : Schedule 4, Patrols S ∧ S.v = v ∧ S.L = (∑ i, v i)/2 := by
  refine ⟨part (v 0) (v 1) (v 2) (v 3) (hv 0) (hv 1) (hv 2) (hv 3),
    part_patrols_nonnegative _ _ _ _ _ _ _ _,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · rw [Fin.sum_univ_four]; rfl

theorem four_agents_partition_attains (v0 v1 v2 v3 : ℝ) (h0 : 0 < v0) (h1 : 0 < v1) (h2 : 0 < v2) (h3 : 0 < v3) :
    ∃ S : Schedule 4, Patrols S ∧ S.v 0 = v0 ∧ S.v 1 = v1 ∧ S.v 2 = v2 ∧ S.v 3 = v3 ∧
      S.L = (v0 + v1 + v2 + v3) / 2 :=
  ⟨part v0 v1 v2 v3 h0.le h1.le h2.le h3.le, part_patrols v0 v1 v2 v3 h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl⟩

theorem greatest_of_partition_bound (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (bound : ∀ S : Schedule 4, Patrols S → S.v = ![a,b,c,d] → S.L ≤ (a+b+c+d)/2) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v = ![a,b,c,d] ∧ S.L = L} ((a+b+c+d)/2) := by
  constructor
  · obtain ⟨S, h, h0, h1, h2, h3, hL⟩ := four_agents_partition_attains a b c d ha hb hc hd
    refine ⟨S, h, ?_, hL⟩
    funext i
    fin_cases i <;> assumption
  · rintro L ⟨S, h, hv, rfl⟩
    exact bound S h hv

end Patrolling
