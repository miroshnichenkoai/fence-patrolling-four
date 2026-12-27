import Bound.Confined
import Bound.EqualGuardOptimum
import Bound.Exported.FastBridge
import Bound.Exported.AnchoredLower
import Bound.Exported.AnchoredFive
import Bound.Exported.AnchoredMiddle
import Bound.Exported.AnchoredTwo
import Bound.Exported.AnchoredThirteen
import Bound.Exported.AnchoredUpper

namespace Patrolling

private theorem three_equal_bridge_bound (S : Schedule 4) (h : Patrols S) (b d : ℝ)
    (hv : S.v = ![b,b,b,d]) (hd : 0 < d) (lo : 3*b < d) (hi : 2*d ≤ 7*b) :
    S.L ≤ (3*b+d)/2 := by
  let T := S.reindex (Equiv.swap 0 3)
  have vs : T.v = ![d,b,b,b] := by
    funext i; fin_cases i <;> norm_num [T, Schedule.reindex, hv, Equiv.swap_apply_def]
  let P := T.scale (1/d) (one_div_pos.mpr hd).le
  have vP (i : Fin 4) : P.v i = (![d,b,b,b] : Fin 4 → ℝ) i / d := by
    change 1/d*T.v i = _
    rw [vs]; ring
  have low : (2:ℝ)/7 ≤ b/d := (le_div_iff₀ hd).mpr (by linarith)
  have high : b/d < (1:ℝ)/3 := (div_lt_iff₀ hd).mpr (by linarith)
  have cap := T.le_of_scale hd (fast_bridge P (h.reindex _ |>.scale (one_div_pos.mpr hd))
    (b/d) low high (by simpa [hd.ne'] using vP 0) (vP 1) (vP 2) (vP 3))
  change S.L ≤ d * ((1+3*(b/d))/2) at cap
  convert cap using 1 <;> field_simp [hd.ne'] <;> ring

theorem three_equal_partition_greatest (b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    IsGreatest {L : ℝ | ∃ S : Schedule 4, Patrols S ∧ S.v = ![b,b,b,d] ∧ S.L = L} ((3*b+d)/2) := by
  have nn (i : Fin 4) : 0 ≤ (![b,b,b,d] : Fin 4 → ℝ) i := by fin_cases i <;> assumption
  have total : (∑ i, (![b,b,b,d] : Fin 4 → ℝ) i) = 3*b+d := by
    rw [Fin.sum_univ_four]; change b+b+b+d=3*b+d; ring
  obtain ⟨T,pat,vel,len⟩ := partition_attains_nonnegative _ nn
  refine ⟨⟨T,pat,vel,by rwa [total] at len⟩,?_⟩
  rintro l ⟨S,h,vs,rfl⟩
  by_cases positive : 0 < b ∧ 0 < d
  · by_cases old : d ≤ 3*b/2 ∨ d = 2*b ∨ (5*b/2 ≤ d ∧ d ≤ 3*b) ∨ 7*b/2 ≤ d
    · exact (three_equal_extended_greatest b d positive.1 positive.2 old).2 ⟨S,h,vs,rfl⟩
    · push Not at old
      obtain ⟨near,_,middle,far⟩ := old
      by_cases fast : 5*b/2 ≤ d
      · exact three_equal_bridge_bound S h b d vs positive.2 (middle fast) (by linarith)
      by_contra! better
      obtain ⟨A,patrol,velA,lenA,left,right⟩ :=
        equal_guard_rosters S h b d positive.1 (by linarith) vs better
      have bound : 2*A.L ≤ 3*b+d := by
        by_cases h₁ : 3*d ≤ 5*b
        · exact AnchoredLower.bound A patrol b d positive.1 (by linarith) h₁ velA left right
        by_cases h₂ : 4*d ≤ 7*b
        · exact AnchoredFive.bound A patrol b d positive.1 (by linarith) h₂ velA left right
        by_cases h₃ : d ≤ 2*b
        · exact AnchoredMiddle.bound A patrol b d positive.1 (by linarith) (by linarith) velA left right
        by_cases h₄ : 6*d ≤ 13*b
        · exact AnchoredTwo.bound A patrol b d positive.1 (by linarith) h₄ velA left right
        by_cases h₅ : 4*d ≤ 9*b
        · exact AnchoredThirteen.bound A patrol b d positive.1 (by linarith) h₅ velA left right
        · exact AnchoredUpper.bound A patrol b d positive.1 (by linarith) (by linarith) velA left right
      linarith only [bound,lenA,better]
  · have zero : ∃ i, S.v i = 0 := by
      by_cases bp : 0 < b
      · exact ⟨3, by rw [vs]; change d=0; by_contra hn; exact positive ⟨bp,lt_of_le_of_ne hd (Ne.symm hn)⟩⟩
      · exact ⟨0, by rw [vs]; change b=0; linarith⟩
    obtain ⟨i,hi⟩ := zero
    simpa only [vs,total] using four_agents_of_zero_speed S h i hi

theorem four_agents_three_equal_any_order (S : Schedule 4) (h : Patrols S) (j : Fin 4)
    (b : ℝ) (other : ∀ i, i ≠ j → S.v i = b) : S.L ≤ (3*b+S.v j)/2 := by
  let σ := Equiv.swap j (3 : Fin 4)
  let T := S.reindex σ
  have endv : σ 3 = j := Equiv.swap_apply_right ..
  have slow (i : Fin 4) (hi : i ≠ 3) : T.v i = b :=
    other _ (fun eq => hi (σ.injective (eq.trans endv.symm)))
  have vel : T.v = ![b,b,b,S.v j] := by
    funext i; rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact slow 0 (by decide)
    · exact slow 1 (by decide)
    · exact slow 2 (by decide)
    · change S.v (σ 3) = S.v j; rw [endv]
  have hb : 0 ≤ b := by simpa [vel] using T.v_nonneg 0
  exact (three_equal_partition_greatest b (S.v j) hb (S.v_nonneg j)).2
    (show S.L ∈ {l : ℝ | ∃ A : Schedule 4, Patrols A ∧ A.v = ![b,b,b,S.v j] ∧ A.L=l} from
      ⟨T,h.reindex σ,vel,rfl⟩)

theorem four_agents_three_equal_envelope (S : Schedule 4) (h : Patrols S) (a b c d : ℝ)
    (hv : S.v = ![a,b,c,d]) (ab : a ≤ b) (bc : b ≤ c) : 2*S.L ≤ 3*c+d := by
  let v : Fin 4 → ℝ := ![c,c,c,d]
  have larger (i) : S.v i ≤ v i := by
    rw [hv]; fin_cases i <;> first | exact ab.trans bc | exact bc | exact le_rfl
  let T : Schedule 4 := { S with
    v := v
    speed := fun i s t => (S.speed i s t).trans (mul_le_mul_of_nonneg_right (larger i) (abs_nonneg _)) }
  have upper := (three_equal_partition_greatest c d (by simpa [hv] using S.v_nonneg 2)
    (by simpa [hv] using S.v_nonneg 3)).2
    (show T.L ∈ {l : ℝ | ∃ R : Schedule 4, Patrols R ∧ R.v = ![c,c,c,d] ∧ R.L = l} from ⟨T,h,rfl,rfl⟩)
  change S.L ≤ (3*c+d)/2 at upper
  linarith

end Patrolling
