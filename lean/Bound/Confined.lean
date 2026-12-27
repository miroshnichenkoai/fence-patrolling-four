import Bound.ThreeAgents

namespace Patrolling

private def collapseInterval (a b x : ℝ) : ℝ := max (min x a) (x - (b - a))

private theorem collapseInterval_distance (a b x y : ℝ) :
    |collapseInterval a b x - collapseInterval a b y| ≤ |x - y| := by
  have hyx := neg_abs_le (x - y)
  have hxy := le_abs_self (x - y)
  simp only [collapseInterval, min_def, max_def, abs_le]
  split_ifs <;> constructor <;> linarith

private def Schedule.eraseInterval {k : ℕ} (S : Schedule (k + 1)) (i : Fin (k + 1))
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ S.L) : Schedule k where
  L := S.L - (b - a)
  v j := S.v (i.succAbove j)
  pos j t := collapseInterval a b (S.pos (i.succAbove j) t)
  speed j s t := (collapseInterval_distance a b _ _).trans (S.speed (i.succAbove j) s t)
  inside j t := by
    obtain ⟨hl, hr⟩ := S.inside (i.succAbove j) t
    exact ⟨le_max_of_le_left (le_min hl ha), max_le (by linarith [min_le_right (S.pos (i.succAbove j) t) a])
      (by linarith)⟩

private theorem PatrolsThrough.eraseInterval {k : ℕ} {S : Schedule (k + 1)} {H : ℝ} (h : PatrolsThrough S H) (i : Fin (k + 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.L) (hi : ∀ t ∈ Set.Ico 0 H, S.pos i t ∈ Set.Ico a b) :
    PatrolsThrough (S.eraseInterval i a b ha hb) H := by
  intro x hx T hT
  have hx0 : 0 ≤ x := hx.1
  have hxL : x ≤ S.L - (b - a) := hx.2
  have lift (y : ℝ) (hy : y ∈ Set.Icc 0 S.L) (ho : y < a ∨ b ≤ y) (he : collapseInterval a b y = x) :
      ∃ j, ∃ t ∈ Set.Ico (T - 1) T, (S.eraseInterval i a b ha hb).pos j t = x := by
    obtain ⟨j, t, ht, hj⟩ := h y hy T hT
    have hji : j ≠ i := by
      rintro rfl
      obtain ⟨hlo, hhi⟩ := hi t ⟨by linarith [ht.1, hT.1], ht.2.trans_le hT.2⟩
      rcases ho with hleft | hright <;> linarith
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hji
    exact ⟨m, t, ht, by change collapseInterval a b (S.pos (i.succAbove m) t) = x; rw [hm, hj, he]⟩
  rcases lt_or_ge x a with hleft | hright
  · apply lift x ⟨hx0, by linarith⟩ (Or.inl hleft)
    simp [collapseInterval, min_eq_left hleft.le, max_eq_left (show x - (b - a) ≤ x by linarith)]
  · apply lift (x + (b - a)) ⟨by linarith, by linarith⟩ (Or.inr (by linarith))
    rw [collapseInterval, min_eq_right (by linarith), add_sub_cancel_right, max_eq_right hright]

private theorem Patrols.eraseInterval {k : ℕ} {S : Schedule (k + 1)} (h : Patrols S) (i : Fin (k + 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.L) (hi : ∀ t, 0 ≤ t → S.pos i t ∈ Set.Ico a b) :
    Patrols (S.eraseInterval i a b ha hb) := by
  intro x hx T hT
  exact ((h.through T).eraseInterval i ha hab hb (fun t ht => hi t ht.1)) x hx T ⟨hT, le_rfl⟩

private theorem confined_right (S : Schedule 4) (h : Patrols S) (i : Fin 4) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < S.L) (hi : ∀ t, 0 ≤ t → S.pos i t ∈ Set.Icc a b) :
    S.L ≤ (b - a) + (∑ j : Fin 3, S.v (i.succAbove j)) / 2 := by
  by_contra! hcon
  set δ := min ((S.L - b) / 2) ((S.L - ((b - a) + (∑ j : Fin 3, S.v (i.succAbove j)) / 2)) / 2) with hδ
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hdL : δ ≤ (S.L - b) / 2 := min_le_left _ _
  have hdgap : δ ≤ (S.L - ((b - a) + (∑ j : Fin 3, S.v (i.succAbove j)) / 2)) / 2 := min_le_right _ _
  have hb' : b + δ ≤ S.L := by linarith
  have h' := h.eraseInterval i ha (show a ≤ b + δ by linarith) hb'
    (fun t ht => ⟨(hi t ht).1, by linarith [(hi t ht).2]⟩)
  have key := three_agents_all _ h'
  change S.L - (b + δ - a) ≤ (∑ j : Fin 3, S.v (i.succAbove j)) / 2 at key
  linarith

theorem four_agents_confined (S : Schedule 4) (h : Patrols S) (i : Fin 4) {a b t₀ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.L) (ht₀ : 0 ≤ t₀)
    (hi : ∀ t, t₀ ≤ t → S.pos i t ∈ Set.Icc a b) : S.L ≤ (b - a) + (∑ j : Fin 3, S.v (i.succAbove j)) / 2 := by
  have hs : ∀ t, 0 ≤ t → (S.shift t₀).pos i t ∈ Set.Icc a b := fun t ht => hi (t + t₀) (by linarith)
  rcases hb.lt_or_eq with hright | rfl
  · exact confined_right (S.shift t₀) (h.shift ht₀) i ha hab hright hs
  rcases ha.eq_or_lt with hleft | hleft
  · have hsum : 0 ≤ ∑ j : Fin 3, S.v (i.succAbove j) := Finset.sum_nonneg fun j _ => S.v_nonneg _
    linarith
  · have hc := confined_right (S.shift t₀).reflect (h.shift ht₀).reflect i (a := 0) (b := S.L - a)
      (by rfl) (by linarith) (by change S.L - a < S.L; linarith) (fun t ht => by
        change S.L - S.pos i (t + t₀) ∈ Set.Icc 0 (S.L - a)
        obtain ⟨h1, h2⟩ := hi (t + t₀) (by linarith)
        exact ⟨by linarith, by linarith⟩)
    change S.L ≤ (S.L - a - 0) + (∑ j : Fin 3, S.v (i.succAbove j)) / 2 at hc
    simpa using hc

theorem four_agents_of_confined (S : Schedule 4) (h : Patrols S) (i : Fin 4) {a b t₀ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ S.L) (ht₀ : 0 ≤ t₀)
    (hi : ∀ t, t₀ ≤ t → S.pos i t ∈ Set.Icc a b) (hw : b - a ≤ S.v i / 2) : S.L ≤ (∑ j, S.v j) / 2 := by
  have hc := four_agents_confined S h i ha hab hb ht₀ hi
  rw [Fin.sum_univ_succAbove S.v i]
  linarith

theorem four_agents_of_zero_speed (S : Schedule 4) (h : Patrols S) (i : Fin 4) (hi : S.v i = 0) :
    S.L ≤ (∑ j, S.v j) / 2 := by
  obtain ⟨hl, hr⟩ := S.inside i 0
  refine four_agents_of_confined S h i hl le_rfl hr (t₀ := 0) le_rfl ?_ (by rw [hi]; linarith)
  intro t _
  have hd := S.speed i t 0
  rw [hi, zero_mul] at hd
  have he := sub_eq_zero.mp (abs_nonpos_iff.mp hd)
  exact ⟨he.ge, he.le⟩

end Patrolling

namespace Patrolling

private theorem contract_span_right {k : ℕ} {H : ℝ} (S : Schedule (k+1)) (h : PatrolsThrough S H) (i : Fin (k+1))
    (a b M : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < S.L) (hm : M < S.L - (b-a))
    (hband : ∀ t ∈ Set.Icc 0 H, S.pos i t ∈ Set.Icc a b) :
    ∃ T : Schedule k, PatrolsThrough T H ∧ T.v = (fun j => S.v (i.succAbove j)) ∧ M ≤ T.L ∧
      ∀ j s t, |T.pos j s - T.pos j t| ≤ |S.pos (i.succAbove j) s - S.pos (i.succAbove j) t| := by
  let e := min (S.L-b) (S.L-(b-a)-M)
  have he : 0 < e := lt_min (sub_pos.mpr hb) (sub_pos.mpr hm)
  have he₁ : e ≤ S.L-b := min_le_left _ _
  have he₂ : e ≤ S.L-(b-a)-M := min_le_right _ _
  have hr : b+e ≤ S.L := by linarith
  refine ⟨S.eraseInterval i a (b+e) ha hr, h.eraseInterval i ha (by linarith) hr ?_, rfl, ?_, ?_⟩
  · intro t ht
    have := hband t ⟨ht.1,ht.2.le⟩
    exact ⟨this.1, by linarith [this.2]⟩
  · change M ≤ S.L-(b+e-a)
    linarith
  · exact fun _ _ _ => collapseInterval_distance _ _ _ _

theorem contract_span_through {k : ℕ} (S : Schedule (k+1)) {H : ℝ} (h : PatrolsThrough S H)
    (i : Fin (k+1)) (hH : 0 ≤ H) (d M : ℝ) (hM : 0 ≤ M) (hroom : M < S.L-d)
    (hspan : ∀ s ∈ Set.Icc 0 H, ∀ t ∈ Set.Icc 0 H, |S.pos i s - S.pos i t| ≤ d) :
    ∃ T : Schedule k, PatrolsThrough T H ∧ T.v = (fun j => S.v (i.succAbove j)) ∧ M ≤ T.L ∧
      ∀ j s t, |T.pos j s - T.pos j t| ≤ |S.pos (i.succAbove j) s - S.pos (i.succAbove j) t| := by
  have hne : (Set.Icc (0:ℝ) H).Nonempty := ⟨0,le_rfl,hH⟩
  obtain ⟨u,hu,low⟩ := isCompact_Icc.exists_isMinOn hne (S.continuous_pos i).continuousOn
  obtain ⟨v,hv,high⟩ := isCompact_Icc.exists_isMaxOn hne (S.continuous_pos i).continuousOn
  let a := S.pos i u
  let b := S.pos i v
  have hband (t : ℝ) (ht : t ∈ Set.Icc 0 H) : S.pos i t ∈ Set.Icc a b := ⟨low ht,high ht⟩
  have ha : 0 ≤ a := (S.inside i u).1
  have hb : b ≤ S.L := (S.inside i v).2
  have hab : a ≤ b := low hv
  have hd : b-a ≤ d := (abs_le.mp (hspan v hv u hu)).2
  by_cases hright : b < S.L
  · exact contract_span_right S h i a b M ha hab hright (by linarith) hband
  · have hleft : 0 < a := by linarith
    obtain ⟨T,ht,hvT,hl,ho⟩ := contract_span_right S.reflect h.reflect i (S.L-b) (S.L-a) M
      (by linarith) (by linarith) (by change S.L-a < S.L; linarith)
      (by change M < S.L-((S.L-a)-(S.L-b)); linarith)
      (by intro t ht; obtain ⟨hl,hr⟩ := hband t ht; change S.L-S.pos i t ∈ Set.Icc _ _; constructor <;> linarith)
    refine ⟨T,ht,hvT,hl,fun j s t => ?_⟩
    have key := ho j s t
    change _ ≤ |(S.L-S.pos (i.succAbove j) s)-(S.L-S.pos (i.succAbove j) t)| at key
    rwa [sub_sub_sub_cancel_left, abs_sub_comm (S.pos (i.succAbove j) t) (S.pos (i.succAbove j) s)] at key

end Patrolling
