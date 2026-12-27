import Bound.Exported.MediumOffset760
import Bound.Exported.MediumOffset990
import Bound.Exported.PeakContact760
import Bound.Exported.CrossMetric25
import Bound.Exported.CrossMetric27
import Bound.Exported.CrossMetric28
import Bound.Exported.CrossMetric34
import Bound.Exported.MediumMetric17
import Bound.Exported.MediumMetric27
import Bound.Exported.MediumMetric29
import Bound.Exported.MediumMetric32
import Bound.Exported.PeakContact29
import Bound.Exported.PeakContact32
import Bound.Exported.CrossOffset61
import Bound.Exported.CrossMetric13
import Bound.Exported.Medium3568
import Bound.Exported.CrossMetric16
import Bound.Exported.CrossOffset
import Bound.Exported.MediumMetric23
import Bound.Exported.MediumMetric28
import Bound.EndpointSilence
import Bound.EndpointPassage
import Bound.Exported.MediumMetric8
import Bound.Exported.MediumMetric15
import Bound.Exported.CrossMetric14
import Bound.Exported.Omitted3448
import Bound.Exported.MediumOffset137
import Bound.Exported.MediumOffset140
import Bound.RenewalBudgets
import Bound.Exported.MediumMetric25
import Bound.GuardFormula
import Bound.TwoVisitWindows

namespace Patrolling.RenewalCoefficient

theorem cross_case (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (hv : S.v=![a,b,c,d]) (hapos : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (gain : threshold a b c d < S.L) (better : (∑ i,S.v i)/2 < S.L) : CrossCase a b c d := by
  by_contra no
  simp only [CrossCase,not_or,not_lt] at no
  obtain ⟨none,fail,top,p,q,r,s,t,u⟩ := no
  have H := apart_cost S h a b c d hv hab hbc hcd gain
  have first := no_first_pair S h a b c d hv hapos.le hab hbc hcd gain none
  have ac : Apart S 0 2 := H 1 (cost_of_parts p q)
  have middle : Apart S 1 2 := H 3 (cost_of_parts r s)
  have bd : Apart S 1 3 := H 4 (cost_of_parts t u)
  have long : d < S.L := top.trans_lt gain
  have short (i) : S.v i < S.L := by rw [hv]; fin_cases i <;> simp <;> linarith
  obtain ⟨T,pat,vel,len,left,right⟩ := separate_teams S h better short 0 2 3 1 (by decide) ac (by
    intro j ne
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact first.symm
    · exact (ne rfl).elim
    · exact middle
    · exact bd)
  have w : EndpointWitness ![a,b,c,d] S.L 0 2 := ⟨T,10,pat,vel.trans hv,len,by norm_num,left,right⟩
  have part := better
  rw [hv] at part
  apply fail
  unfold threshold at gain
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have p := w.cross_guard _ (9/8) gain (by norm_num)
    exact p
  · have p := w.chain 1 (by decide) (by decide) _ 1 (7/6:ℝ) (1/6:ℝ) (1/3:ℝ) gain part (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact p
  · have p := w.chain 1 (by decide) (by decide) _ 1 (9/8:ℝ) (1/8:ℝ) (3/8:ℝ) gain part (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact p
  · have p := w.formula_conditions 1 (by decide) (by decide) _ (14/25:ℝ) gain part (show 0 < b by linarith) (show 0 < a by linarith) (show 0 ≤ c by linarith) (show b ≤ d by linarith) (show a ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.cross_guard _ (35/32:ℝ) gain (by norm_num)
    exact p
  · have p := w.cross_guard _ (39/32:ℝ) gain (by norm_num)
    exact p
  · have p := w.two_visit_windows 1 (by decide) (by rw [Fin.sum_univ_four]; change a+b+c+d=a+c+b+d; ring) _ 1 (39/64:ℝ) gain (by norm_num) (by norm_num) (by norm_num)
    norm_num [TwoWindows0,TwoVisitWindowConditions,max_def] at p ⊢ <;> exact p
  · have p := w.two_visit_windows 1 (by decide) (by rw [Fin.sum_univ_four]; change a+b+c+d=a+c+b+d; ring) _ (25/24:ℝ) (7/12:ℝ) gain (by norm_num) (by norm_num) (by norm_num)
    norm_num [TwoWindows4,TwoVisitWindowConditions,max_def] at p ⊢ <;> exact p
  · exact cross_strip w hapos hab hbc hcd gain
  · have cut := CrossMetric14.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Cross14,not_or,not_lt] at no
    rcases cut with z|z|z|z <;> linarith
  · have cut := CrossMetric16.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Cross16,not_or,not_lt] at no
    rcases cut with z|z|z|z <;> linarith
  · have cut := CrossOffset.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [CrossOff,not_or,not_lt] at no
    rcases cut with z|z|z|z <;> linarith
  · exact CrossMetric13.alternatives w _ gain hapos hab hbc hcd
  · exact CrossOffset61.alternatives w _ gain hapos hab hbc hcd
  · exact w.cross_guard _ (10/9:ℝ) gain (by norm_num)
  · exact CrossMetric25.alternatives w _ gain hapos hab hbc hcd
  · exact CrossMetric27.alternatives w _ gain hapos hab hbc hcd
  · simpa only [Cross28,div_one] using CrossMetric28.alternatives w _ gain hapos hab hbc hcd
  · exact CrossMetric34.alternatives w _ gain hapos hab hbc hcd
  · have p := w.formula_conditions 1 (by decide) (by decide) _ (13/20:ℝ) gain part (show 0 < b by linarith) (show 0 < a by linarith) (show 0 ≤ c by linarith) (show b ≤ d by linarith) (show a ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 1 (by decide) (by decide) _ (18/25:ℝ) gain part (show 0 < b by linarith) (show 0 < a by linarith) (show 0 ≤ c by linarith) (show b ≤ d by linarith) (show a ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 1 (by decide) (by decide) _ (59/100:ℝ) gain part (show 0 < b by linarith) (show 0 < a by linarith) (show 0 ≤ c by linarith) (show b ≤ d by linarith) (show a ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 1 (by decide) (by decide) _ (31/50:ℝ) gain part (show 0 < b by linarith) (show 0 < a by linarith) (show 0 ≤ c by linarith) (show b ≤ d by linarith) (show a ≤ d by linarith) (show c ≤ d by linarith)
    exact p

private theorem medium_tests_of_witness {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (hapos : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (gain : threshold a b c d < L) (part : (∑ i, (![a,b,c,d] : Fin 4 → ℝ) i)/2 < L) :
    MediumTests a b c d := by
  have ha := hapos.le
  unfold threshold at gain
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have p := w.pack_2334 _ gain ha hab hbc hcd
    rcases p with z | z | z
    · exact Or.inl (by linarith only [z])
    · exact Or.inr (Or.inl (by linarith only [z]))
    · exact Or.inr (Or.inr ((by linarith only [z])))
  · have p := w.formula_conditions 0 (by decide) (by decide) _ (11/16:ℝ) gain part (show 0 < a by linarith) (show 0 < b by linarith) (show 0 ≤ c by linarith) (show a ≤ d by linarith) (show b ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 0 (by decide) (by decide) _ (11/18:ℝ) gain part (show 0 < a by linarith) (show 0 < b by linarith) (show 0 ≤ c by linarith) (show a ≤ d by linarith) (show b ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 0 (by decide) (by decide) _ (5/7:ℝ) gain part (show 0 < a by linarith) (show 0 < b by linarith) (show 0 ≤ c by linarith) (show a ≤ d by linarith) (show b ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := w.formula_conditions 0 (by decide) (by decide) _ (7/9:ℝ) gain part (show 0 < a by linarith) (show 0 < b by linarith) (show 0 ≤ c by linarith) (show a ≤ d by linarith) (show b ≤ d by linarith) (show c ≤ d by linarith)
    exact p
  · have p := Patrolling.MediumMetric25.alternatives w _ gain hapos hab hbc hcd
    rcases p with z | z | z
    · exact Or.inl (by linarith only [z])
    · exact Or.inr (Or.inl (by linarith only [z]))
    · exact Or.inr (Or.inr ((by linarith only [z])))
  · exact medium_strip w hapos hab hbc hcd gain
  · have cut := Patrolling.MediumMetric8.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium8,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := Patrolling.MediumMetric15.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium15,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := MediumOffset137.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Offset137,not_or,not_lt] at no
    rcases cut with z|z|z|z <;> linarith
  · have cut := MediumOffset140.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Offset140,not_or,not_lt] at no
    rcases cut with z|z|z|z <;> linarith
  · have cut := MediumMetric23.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium23,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := MediumMetric28.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium28,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · exact Medium3568.alternatives w _ gain hapos hab hbc hcd
  · have cut := MediumMetric17.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium17,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · exact MediumMetric27.alternatives w _ gain hapos hab hbc hcd
  · have cut := MediumMetric29.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium29,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := MediumMetric32.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium32,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := MediumOffset760.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium760,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith
  · have cut := MediumOffset990.alternatives w _ gain hapos hab hbc hcd
    by_contra no
    simp only [Medium990,not_or,not_lt] at no
    rcases cut with z|z|z <;> linarith

theorem medium_case (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (hv : S.v=![a,b,c,d]) (hapos : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (gain : threshold a b c d < S.L) (better : (∑ i,S.v i)/2 < S.L) : MediumCase a b c d := by
  by_contra no
  simp only [MediumCase,not_or,not_lt] at no
  obtain ⟨none,fail,top,p,q,r,s,t,u⟩ := no
  have ha := hapos.le
  have H := apart_cost S h a b c d hv hab hbc hcd gain
  have first := no_first_pair S h a b c d hv ha hab hbc hcd gain none
  have ac : Apart S 0 2 := H 1 (cost_of_parts p q)
  have ad : Apart S 0 3 := H 2 (cost_of_parts r s)
  have middle : Apart S 1 2 := H 3 (cost_of_parts t u)
  have long : d < S.L := top.trans_lt gain
  have short (i) : S.v i < S.L := by rw [hv]; fin_cases i <;> simp <;> linarith
  obtain ⟨T,pat,vel,len,left,right⟩ := separate_teams S h better short 1 2 3 0 (by decide) middle (by
    intro j ne
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact first
    · exact ac
    · exact ad)
  have w : EndpointWitness ![a,b,c,d] S.L 1 2 := ⟨T,10,pat,vel.trans hv,len,by norm_num,left,right⟩
  have part := better
  rw [hv] at part
  exact fail (medium_tests_of_witness w hapos hab hbc hcd gain part)

private theorem off_of_apart (S : Schedule 4) (h : Patrols S) (part : (∑ i,S.v i)/2 < S.L)
    (m : Fin 4) (away : ∀ j, j≠m → Apart S m j) (t : ℝ) (late : 10 ≤ t) :
    S.pos m t≠0 ∧ S.pos m t≠S.L := by
  refine ⟨absent_of_no_outgoing S h part m 10 (by norm_num)
    (fun j ne => (away j ne).roots.1) t late, ?_⟩
  intro hit
  exact absent_of_no_outgoing S.reflect h.reflect part m 10 (by norm_num)
    (fun j ne => (away j ne).roots.2) t late (sub_eq_zero.mpr hit.symm)

theorem slowest_off (S : Schedule 4) (h : Patrols S) (part : (∑ i,S.v i)/2 < S.L)
    (first : Apart S 0 1) (ac : Apart S 0 2) (ad : Apart S 0 3) :
    ∀ t, 10 ≤ t → S.pos 0 t≠0 ∧ S.pos 0 t≠S.L := by
  have away (j) (ne : j≠0) : Apart S 0 j := by
    rcases fin4_cases j with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact first
    · exact ac
    · exact ad
  exact off_of_apart S h part 0 away

theorem absent_board (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (part : (∑ i,S.v i)/2 < S.L) : AbsentBoard a b c d := by
  by_contra no
  simp only [AbsentBoard,not_or,not_lt] at no
  obtain ⟨none,p,q,r,s,low,mid,high⟩ := no
  have H := apart_cost S h a b c d v ab bc cd gain
  have first := no_first_pair S h a b c d v ap.le ab bc cd gain none
  have ac : Apart S 0 2 := H 1 (cost_of_parts p q)
  have ad : Apart S 0 3 := H 2 (cost_of_parts r s)
  have off := slowest_off S h part first ac ad
  have witness : Omitted3448.Witness ![a,b,c,d] S.L :=
    ⟨S,10,h,v,rfl,by norm_num,fun t ht => (off t ht).1,fun t ht => (off t ht).2⟩
  unfold threshold at gain
  rcases Omitted3448.alternatives witness _ gain ap ab bc cd with bad|bad|bad <;>
    linarith only [bad,low,mid,high]

theorem silence_case (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (part : (∑ i,S.v i)/2 < S.L) : Silence a b c d := by
  by_contra no
  simp only [Silence,not_or,not_lt] at no
  obtain ⟨none,top,p,q,r,s,small,tight⟩ := no
  have H := apart_cost S h a b c d v ab bc cd gain
  have first := no_first_pair S h a b c d v ap.le ab bc cd gain none
  have away (j) (ne : j≠1) : Apart S 1 j := by
    rcases fin4_cases j with rfl|rfl|rfl|rfl
    · exact first.symm
    · exact (ne rfl).elim
    · exact H 3 (cost_of_parts p q)
    · exact H 4 (cost_of_parts r s)
  have short : d < S.L := top.trans_lt gain
  have cap := off_partner_bound S h 0 1 2 3 (by decide) (by decide) (Fin.sum_univ_four _)
    (by rw [v]; exact ab) part (by rw [v]; exact cd.trans_lt short) (by rw [v]; exact short)
    10 (by norm_num) (off_of_apart S h part 1 away)
  rw [v] at cap
  have low : (2-a/(2*b))*a ≤ 2*a :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (div_nonneg ap.le (by linarith))) ap.le
  unfold threshold at gain
  apply gain.not_ge
  refine cap.trans (max_le ?_ ?_)
  · change 2*((2-a/(2*b))*a) ≤ _
    linarith only [low,small]
  · change (2-a/(2*b))*a+(b+c+d)/2 ≤ _
    linarith only [low,tight]

private theorem peak_contact (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (s t : ℝ) (ls : 10 ≤ s) (lt : 10 ≤ t) (near : |s-t| ≤ 1)
    (z : S.pos 0 s=0) (e : S.pos 3 t=0) : PeakTests a b c d := by
  let σ : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
  let T := S.reindex σ
  have speeds : T.v=![a,d,b,c] := by
    change S.v ∘ σ=_
    rw [v]
    funext i; fin_cases i <;> rfl
  have p := h.reindex σ
  have pos (i) : 0 < T.v i := by rw [speeds]; fin_cases i <;> simp <;> linarith
  let U := threshold a b c d
  have un : 0 ≤ U := by unfold U threshold; linarith
  have high : U < T.L := gain
  have z0 : T.pos 0 s=0 := z
  have z1 : T.pos 1 t=0 := e
  refine ⟨?_,?_,?_,?_⟩
  · by_contra no
    simp only [PeakPair,not_or,not_lt] at no
    have away := apart_cost S h a b c d v ab bc cd gain 2 (cost_of_parts no.1 no.2)
    exact away s t ls lt near (Or.inl ⟨z,e⟩)
  · by_contra no
    simp only [Peak29,not_or,not_lt] at no
    obtain ⟨ha,hb,hc,hd⟩ := no
    have lim := PeakContact29.bound T p s t ls lt near z0 z1 (2*U/348) (by linarith) pos (by
      intro i; rw [speeds]; unfold U threshold; fin_cases i <;> norm_num <;> linarith)
    linarith only [lim,high]
  · by_contra no
    simp only [Peak760,not_or,not_lt] at no
    obtain ⟨ha,hb,hc,hd⟩ := no
    have lim := PeakContact760.bound T p s t ls lt near z0 z1 (2*U/128160) (by linarith) pos (by
      intro i; rw [speeds]; unfold U threshold; fin_cases i <;> norm_num <;> linarith)
    linarith only [lim,high]
  · by_contra no
    simp only [Peak32,not_or,not_lt] at no
    obtain ⟨ha,hb,hc,hd⟩ := no
    have lim := PeakContact32.bound T p s t ls lt near z0 z1 (2*U/384) (by linarith) pos (by
      intro i; rw [speeds]; unfold U threshold; fin_cases i <;> norm_num <;> linarith)
    linarith only [lim,high]

private theorem no_peak_pair (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (no : ¬PeakTests a b c d) : Apart S 0 3 := by
  intro s t ls lt near hit
  apply no
  rcases hit with ⟨z,e⟩ | ⟨z,e⟩
  · exact peak_contact S h a b c d v ap ab bc cd gain s t ls lt near z e
  · exact peak_contact S.reflect h.reflect a b c d v ap ab bc cd gain s t ls lt near
      (by change S.L-S.pos 0 s=0; linarith) (by change S.L-S.pos 3 t=0; linarith)

theorem pinned_case (S : Schedule 4) (h : Patrols S)
    (a b c d : ℝ) (v : S.v=![a,b,c,d]) (ap : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (gain : threshold a b c d < S.L) (part : (∑ i,S.v i)/2 < S.L) : Pinned a b c d := by
  by_contra no
  simp only [Pinned,not_or,not_lt] at no
  obtain ⟨none,fail,top,space,low,p,q,peak⟩ := no
  have H := apart_cost S h a b c d v ab bc cd gain
  have first := no_first_pair S h a b c d v ap.le ab bc cd gain none
  have off := slowest_off S h part first (H 1 (cost_of_parts p q))
    (no_peak_pair S h a b c d v ap ab bc cd gain peak)
  have above : (a+2*c+d)/2 < S.L := by unfold threshold at gain; linarith only [gain,low]
  have w := middle_witness_of_absence S h a b c d v ap ab bc cd above (top.trans_lt gain)
    ⟨1/2, by constructor <;> norm_num, by linarith [space.trans_lt gain], by linarith [top.trans_lt gain]⟩ 10 off
  rw [v] at part
  exact fail (medium_tests_of_witness w ap ab bc cd gain part)

end Patrolling.RenewalCoefficient
