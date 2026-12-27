import Bound.Border
import Bound.TimeReverse

namespace Patrolling

private abbrev Positions (k : ℕ) (L : ℝ) := Fin k → ℝ → Set.Icc (0 : ℝ) L

private def respectsSpeeds {k : ℕ} {L : ℝ} (v : Fin k → ℝ) : Set (Positions k L) :=
  {p | ∀ i s t, |(p i s : ℝ) - p i t| ≤ v i * |s - t|}

private theorem isClosed_respectsSpeeds {k : ℕ} {L : ℝ} (v : Fin k → ℝ) :
    IsClosed (respectsSpeeds (L := L) v) := by
  unfold respectsSpeeds
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun s => isClosed_iInter fun t => ?_
  apply isClosed_le <;> fun_prop

private def visitBy {k : ℕ} {L : ℝ} (v : Fin k → ℝ) (i : Fin k) (x l r : ℝ) : Set (Positions k L) :=
  Prod.fst '' {z : Positions k L × Set.Icc l r |
    ∀ s, |(z.1 i s : ℝ) - x| ≤ v i * |s - (z.2 : ℝ)|}

private theorem isClosed_visitBy {k : ℕ} {L : ℝ} (v : Fin k → ℝ) (i : Fin k) (x l r : ℝ) :
    IsClosed (visitBy (L:=L) v i x l r) := by
  apply isClosedMap_fst_of_compactSpace
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => ?_
  apply isClosed_le <;> fun_prop

theorem exists_eligible_visits_of_finite_in_closed {k : ℕ} {ι : Type*} (L : ℝ) (v : Fin k → ℝ) (x l r : ι → ℝ)
    (eligible : ι → Fin k → Prop)
    (K : Set (Fin k → ℝ → ℝ)) (hK : IsClosed K)
    (hfin : ∀ F : Finset ι, ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ S.pos ∈ K ∧ ∀ q ∈ F,
      ∃ i, eligible q i ∧ ∃ t ∈ Set.Icc (l q) (r q), S.pos i t = x q) :
    ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ S.pos ∈ K ∧ ∀ q,
      ∃ i, eligible q i ∧ ∃ t ∈ Set.Icc (l q) (r q), S.pos i t = x q := by
  classical
  let C (q : ι) := ⋃ i : {j // eligible q j}, visitBy (L:=L) v i.val (x q) (l q) (r q)
  let unbox (p : Positions k L) := fun i t => (p i t : ℝ)
  have continuous_unbox : Continuous unbox := by dsimp [unbox]; fun_prop
  have hcompact := ((isClosed_respectsSpeeds (L := L) v).inter (hK.preimage continuous_unbox)).isCompact
  obtain ⟨p, hp, hall⟩ := hcompact.inter_iInter_nonempty C
    (fun q => isClosed_iUnion_of_finite (fun i => isClosed_visitBy v i.val (x q) (l q) (r q))) (by
      intro F
      obtain ⟨S, hL, hv, hC, hF⟩ := hfin F
      let p (i : Fin k) (t : ℝ) : Set.Icc (0 : ℝ) L := ⟨S.pos i t, hL ▸ S.inside i t⟩
      refine ⟨p, ⟨fun i s t => hv ▸ S.speed i s t, hC⟩, Set.mem_iInter.mpr fun q => Set.mem_iInter.mpr fun hq => ?_⟩
      obtain ⟨i, member, t, ht, hx⟩ := hF q hq
      apply Set.mem_iUnion.mpr
      refine ⟨⟨i,member⟩, ⟨p, ⟨t, ht⟩⟩, ?_, rfl⟩
      intro s
      change |S.pos i s - x q| ≤ v i * |s - t|
      rw [← hx, ← hv]
      exact S.speed i s t)
  let S : Schedule k := { L := L, v := v, pos := fun i t => p i t, speed := hp.1, inside := fun i t => (p i t).2 }
  refine ⟨S, rfl, rfl, hp.2, fun q => ?_⟩
  have hq := Set.mem_iInter.mp hall q
  obtain ⟨i, ⟨p', t⟩, hdist, heq⟩ := Set.mem_iUnion.mp hq
  change p' = p at heq
  subst p'
  refine ⟨i.val, i.property, t.val, t.property, ?_⟩
  have hzero := hdist t.val
  simpa [S, sub_eq_zero] using hzero

theorem exists_visits_of_finite_in_closed {k : ℕ} {ι : Type*} (L : ℝ) (v : Fin k → ℝ) (x T : ι → ℝ)
    (K : Set (Fin k → ℝ → ℝ)) (hK : IsClosed K)
    (hfin : ∀ F : Finset ι, ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ S.pos ∈ K ∧ ∀ q ∈ F,
      ∃ i, ∃ t ∈ Set.Icc (T q - 1) (T q), S.pos i t = x q) :
    ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ S.pos ∈ K ∧ ∀ q,
      ∃ i, ∃ t ∈ Set.Icc (T q - 1) (T q), S.pos i t = x q := by
  simpa only [true_and] using exists_eligible_visits_of_finite_in_closed L v x (fun q => T q-1) T
    (fun _ _ => True) K hK (by simpa only [true_and] using hfin)

private theorem exists_visits_of_finite {k : ℕ} {ι : Type*} (L : ℝ) (v : Fin k → ℝ) (x T : ι → ℝ)
    (hfin : ∀ F : Finset ι, ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ ∀ q ∈ F,
      ∃ i, ∃ t ∈ Set.Icc (T q - 1) (T q), S.pos i t = x q) :
    ∃ S : Schedule k, S.L = L ∧ S.v = v ∧ ∀ q,
      ∃ i, ∃ t ∈ Set.Icc (T q - 1) (T q), S.pos i t = x q := by
  obtain ⟨S,hL,hv,-,h⟩ := exists_visits_of_finite_in_closed L v x T Set.univ isClosed_univ (fun F => by
    obtain ⟨S,hL,hv,hF⟩ := hfin F
    exact ⟨S,hL,hv,Set.mem_univ _,hF⟩)
  exact ⟨S,hL,hv,h⟩

def PatrolsAllTimes {k : ℕ} (S : Schedule k) : Prop :=
  ∀ x ∈ Set.Icc 0 S.L, ∀ T : ℝ, ∃ i, ∃ t ∈ Set.Ico (T - 1) T, S.pos i t = x

theorem PatrolsAllTimes.patrols {k : ℕ} {S : Schedule k} (h : PatrolsAllTimes S) : Patrols S :=
  fun x hx T _ => h x hx T

theorem PatrolsAllTimes.shift {k : ℕ} {S : Schedule k} (h : PatrolsAllTimes S) (c : ℝ) :
    PatrolsAllTimes (S.shift c) := by
  intro x hx T
  obtain ⟨i, t, ht, hp⟩ := h x hx (T + c)
  exact ⟨i, t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa [Schedule.shift] using hp⟩

private theorem patrolsAll_of_closed {k : ℕ} (S : Schedule k)
    (h : ∀ x ∈ Set.Icc 0 S.L, ∀ T : ℝ, ∃ i, ∃ t ∈ Set.Icc (T - 1) T, S.pos i t = x) :
    PatrolsAllTimes S := by
  intro x hx T
  have hclosed : PatrolsClosed (S.shift (T - 2)) := by
    intro y hy U _
    obtain ⟨i, u, hu, hp⟩ := h y hy (U + (T - 2))
    refine ⟨i, u - (T - 2), ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    simpa [Schedule.shift] using hp
  obtain ⟨i, u, hu, hp⟩ := patrols_shift_of_closed _ hclosed (δ := 1) zero_lt_one x hx 1 le_rfl
  refine ⟨i, (u + 1) + (T - 2), ⟨by linarith [hu.1], by linarith [hu.2]⟩, hp⟩

theorem PatrolsAllTimes.right_closed {k : ℕ} {S : Schedule k} (h : PatrolsAllTimes S)
    (x : ℝ) (hx : x ∈ Set.Icc 0 S.L) (T : ℝ) :
    ∃ i, ∃ t ∈ Set.Ioc (T - 1) T, S.pos i t = x :=
  S.visit_Ioc_of_future (fun U _ => h x hx U)

theorem PatrolsAllTimes.reverseTime {k : ℕ} {S : Schedule k} (h : PatrolsAllTimes S) :
    PatrolsAllTimes S.reverseTime := by
  intro x hx T
  obtain ⟨i, u, hu, hp⟩ := h.right_closed x hx (1 - T)
  exact ⟨i, -u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simpa [Schedule.reverseTime] using hp⟩

theorem exists_patrol_all_times {k : ℕ} (S : Schedule k) (h : Patrols S) :
    ∃ T : Schedule k, T.L = S.L ∧ T.v = S.v ∧ PatrolsAllTimes T := by
  classical
  let Q := Set.Icc (0 : ℝ) S.L × ℝ
  obtain ⟨R, hL, hv, hR⟩ := exists_visits_of_finite (ι := Q) S.L S.v (fun q => q.1.val) Prod.snd (by
    intro F
    let c := 1 + ∑ q ∈ F, |q.2|
    refine ⟨S.shift c, rfl, rfl, fun q hq => ?_⟩
    have hb := Finset.single_le_sum (s := F) (f := fun q : Q => |q.2|) (fun q _ => abs_nonneg q.2) hq
    have ht : 1 ≤ q.2 + c := by dsimp [c]; linarith [neg_abs_le q.2]
    obtain ⟨i, t, ht, hp⟩ := h q.1 q.1.property (q.2 + c) ht
    exact ⟨i, t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa [Schedule.shift] using hp⟩)
  exact ⟨R, hL, hv, patrolsAll_of_closed R (fun x hx T => hR (⟨x, hL ▸ hx⟩, T))⟩

end Patrolling
