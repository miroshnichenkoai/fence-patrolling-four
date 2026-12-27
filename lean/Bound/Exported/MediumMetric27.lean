import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric27

private def cap : CenteredBox 4 := ![(1,53),(0,53),(1,54),(0,54)]

def pos (i : Fin 1) (j : Fin 28) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,12,14,20]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54],
    #[19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,6,7,10]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 27 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 27 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 20 ![.empty, .empty, node1, .empty]

private def node3 : MidTree 4 := .midState node2

private def node4 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node3]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .ask 18 ![.empty, .empty, node7, .empty]

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 6 ![.empty, node5, .empty, node9]

private def node11 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node12 : MidTree 4 := .split 1 11 node10 node11

private def node13 : MidTree 4 := .split 2 40 node12 node12

private def node14 : MidTree 4 := .ask 6 ![.empty, node5, .empty, .empty]

private def node15 : MidTree 4 := .split 3 37 node13 node14

private def node16 : MidTree 4 := .split 1 23 node15 node11

private def node17 : MidTree 4 := .endState node16

private def node18 : MidTree 4 := .endState node11

private def node19 : MidTree 4 := .ask 10 ![node17, node18, .empty, .empty]

private def node20 : MidTree 4 := .endState node19

private def node21 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, node20]

private def node22 : MidTree 4 := .endState node21

private def node23 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .midState node23

private def node26 : MidTree 4 := .midState node0

private def node27 : MidTree 4 := .split 3 23 node26 node18

private def node28 : MidTree 4 := .split 0 20 node27 node27

private def node29 : MidTree 4 := .split 2 31 node24 node28

private def node30 : MidTree 4 := .split 3 17 node25 node29

private def node31 : MidTree 4 := .split 2 21 node24 node30

private def node32 : MidTree 4 := .split 3 29 node31 node18

private def node33 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node34 : MidTree 4 := .split 3 27 node33 node11

private def node35 : MidTree 4 := .endState node34

private def node36 : MidTree 4 := .ask 17 ![.empty, node35, .empty, node1]

private def node37 : MidTree 4 := .midState node36

private def node38 : MidTree 4 := .ask 6 ![.empty, node32, node37, node25]

private def node39 : MidTree 4 := .ask 19 ![.empty, .empty, node7, .empty]

private def node40 : MidTree 4 := .endState node39

private def node41 : MidTree 4 := .ask 6 ![.empty, node5, .empty, node40]

private def node42 : MidTree 4 := .split 1 14 node41 node11

private def node43 : MidTree 4 := .split 2 27 node38 node42

private def node44 : MidTree 4 := .endState node43

private def node45 : MidTree 4 := .split 3 29 node23 node11

private def node46 : MidTree 4 := .endState node45

private def node47 : MidTree 4 := .ask 17 ![.empty, node46, .empty, node1]

private def node48 : MidTree 4 := .endState node47

private def node49 : MidTree 4 := .ask 10 ![node44, node18, node48, .empty]

private def node50 : MidTree 4 := .midState node49

private def node51 : MidTree 4 := .ask 27 ![.empty, .empty, node22, node50]

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .split 3 27 node0 node11

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 6 ![.empty, node54, .empty, node1]

private def node56 : MidTree 4 := .endState node55

private def node57 : MidTree 4 := .ask 13 ![.empty, node54, node56, node1]

private def node58 : MidTree 4 := .endState node57

private def node59 : MidTree 4 := .ask 17 ![node58, .empty, .empty, node1]

private def node60 : MidTree 4 := .endState node59

private def node61 : MidTree 4 := .ask 6 ![.empty, node18, .empty, .empty]

private def node62 : MidTree 4 := .midState node61

private def node63 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, node62]

private def node64 : MidTree 4 := .endState node63

private def node65 : MidTree 4 := .ask 17 ![node58, node54, .empty, node1]

private def node66 : MidTree 4 := .endState node65

private def node67 : MidTree 4 := .ask 6 ![.empty, node18, node66, .empty]

private def node68 : MidTree 4 := .endState node67

private def node69 : MidTree 4 := .ask 20 ![.empty, .empty, node64, node68]

private def node70 : MidTree 4 := .endState node69

private def node71 : MidTree 4 := .ask 16 ![node70, .empty, node1, .empty]

private def node72 : MidTree 4 := .endState node71

private def node73 : MidTree 4 := .ask 6 ![node52, .empty, node60, node72]

private def node74 : MidTree 4 := .endState node73

private def node75 : MidTree 4 := .split 3 24 node0 node11

private def node76 : MidTree 4 := .endState node75

private def node77 : MidTree 4 := .ask 10 ![.empty, .empty, node76, node18]

private def node78 : MidTree 4 := .midState node77

private def node79 : MidTree 4 := .ask 20 ![.empty, node78, node64, .empty]

private def node80 : MidTree 4 := .endState node79

private def node81 : MidTree 4 := .split 3 19 node0 node11

private def node82 : MidTree 4 := .ask 20 ![.empty, .empty, node76, node18]

private def node83 : MidTree 4 := .endState node82

private def node84 : MidTree 4 := .ask 14 ![.empty, node83, node1, node18]

private def node85 : MidTree 4 := .split 1 26 node39 node84

private def node86 : MidTree 4 := .split 2 34 node33 node85

private def node87 : MidTree 4 := .midState node11

private def node88 : MidTree 4 := .split 3 29 node1 node87

private def node89 : MidTree 4 := .split 1 23 node88 node18

private def node90 : MidTree 4 := .split 3 19 node1 node89

private def node91 : MidTree 4 := .ask 20 ![.empty, .empty, node90, .empty]

private def node92 : MidTree 4 := .ask 20 ![.empty, .empty, node54, node18]

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .endState node81

private def node95 : MidTree 4 := .ask 14 ![.empty, node93, node94, node18]

private def node96 : MidTree 4 := .split 1 26 node91 node95

private def node97 : MidTree 4 := .split 2 34 node33 node96

private def node98 : MidTree 4 := .split 3 9 node86 node97

private def node99 : MidTree 4 := .split 1 32 node98 node95

private def node100 : MidTree 4 := .ask 14 ![.empty, node83, .empty, node18]

private def node101 : MidTree 4 := .split 1 26 node39 node100

private def node102 : MidTree 4 := .split 2 48 node101 node101

private def node103 : MidTree 4 := .ask 14 ![.empty, node93, .empty, node18]

private def node104 : MidTree 4 := .split 1 26 node91 node103

private def node105 : MidTree 4 := .split 2 48 node104 node104

private def node106 : MidTree 4 := .split 3 9 node102 node105

private def node107 : MidTree 4 := .split 1 32 node106 node103

private def node108 : MidTree 4 := .split 2 41 node99 node107

private def node109 : MidTree 4 := .split 3 19 node108 node11

private def node110 : MidTree 4 := .split 2 27 node81 node109

private def node111 : MidTree 4 := .endState node110

private def node112 : MidTree 4 := .split 0 27 node81 node81

private def node113 : MidTree 4 := .endState node112

private def node114 : MidTree 4 := .ask 10 ![node111, .empty, node113, node18]

private def node115 : MidTree 4 := .endState node114

private def node116 : MidTree 4 := .ask 16 ![node80, node115, node1, .empty]

private def node117 : MidTree 4 := .endState node116

private def node118 : MidTree 4 := .ask 0 ![.empty, node74, .empty, node117]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 27 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 27)
    (branch : ∀ i : Fin 4, let e := expand 0 0 b
      if (e i).1 ≤ 2*x ∧ 2*x ≤ (e i).2 then
        checked (ch i) n (some (j,expand j 1 b)) (e.pin i (2*x)) else True) :
    checked (.askAt j x ch) (n+1) none b := by
  apply Bool.and_eq_true_iff.mpr; refine ⟨decide_eq_true hx,List.all_eq_true.mpr ?_⟩
  intro i _; specialize branch i; dsimp only at branch
  by_cases ok : ((expand 0 0 b) i).1 ≤ 2*x ∧ 2*x ≤ ((expand 0 0 b) i).2
  · simpa only [ite_eq_left ok,checked] using branch
  · simp only [ite_eq_right ok]

set_option maxHeartbeats 0 in
private theorem piece0 : checked node22 6 (some (0,![(9,15),(0,17),(1,54),(0,54)])) ![(5,19),(0,23),(54,54),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node50 6 (some (0,![(9,15),(0,17),(1,54),(0,54)])) ![(5,19),(0,23),(1,54),(54,54)] := by decide

private theorem piece2 : checked node51 7 none ![(12,12),(0,11),(1,54),(0,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece1 (by decide) (by decide)

private theorem piece3 : checked node52 7 (some (0,![(1,53),(0,5),(1,54),(0,54)])) ![(12,12),(0,11),(1,54),(0,54)] := endPiece (transfer piece2 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece4 : checked node60 7 (some (0,![(1,53),(0,5),(1,54),(0,54)])) ![(1,53),(0,11),(12,12),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node72 7 (some (0,![(1,53),(0,5),(1,54),(0,54)])) ![(1,53),(0,11),(1,54),(12,12)] := by decide

private theorem piece6 : checked node73 8 none ![(1,53),(0,0),(1,54),(0,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece3 (by decide) (by decide)
  · trivial
  · exact transfer piece4 (by decide) (by decide)
  · exact transfer piece5 (by decide) (by decide)

private theorem piece7 : checked node74 8 (some (0,![(1,53),(0,53),(1,54),(0,54)])) ![(1,53),(0,0),(1,54),(0,54)] := endPiece (transfer piece6 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece8 : checked node80 7 (some (0,![(1,53),(0,53),(1,54),(0,9)])) ![(32,32),(0,53),(1,54),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece9 : checked node81 6 none ![(20,20),(21,43),(1,27),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece10 : checked node99 6 none ![(20,20),(21,43),(28,41),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece11 : checked node107 6 none ![(20,20),(21,43),(42,54),(0,19)] := by decide

private theorem piece12 : checked node108 6 none ![(20,20),(21,43),(28,54),(0,19)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node11 6 none ![(20,20),(21,43),(28,54),(20,39)] := by decide

private theorem piece14 : checked node109 6 none ![(20,20),(21,43),(28,54),(0,39)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

private theorem piece15 : checked node110 6 none ![(20,20),(21,43),(1,54),(0,39)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece14 (by decide) (by decide))

private theorem piece16 : checked node111 6 (some (0,![(1,53),(27,37),(1,54),(0,29)])) ![(20,20),(21,43),(1,54),(0,39)] := endPiece (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node113 6 (some (0,![(1,53),(27,37),(1,54),(0,29)])) ![(1,53),(21,43),(20,20),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node18 6 (some (0,![(1,53),(27,37),(1,54),(0,29)])) ![(1,53),(21,43),(1,54),(20,20)] := by decide

private theorem piece19 : checked node114 7 none ![(1,53),(32,32),(1,54),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece16 (by decide) (by decide)
  · trivial
  · exact transfer piece17 (by decide) (by decide)
  · exact transfer piece18 (by decide) (by decide)

private theorem piece20 : checked node115 7 (some (0,![(1,53),(0,53),(1,54),(0,9)])) ![(1,53),(32,32),(1,54),(0,19)] := endPiece (transfer piece19 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece21 : checked node1 7 (some (0,![(1,53),(0,53),(1,54),(0,9)])) ![(1,53),(0,53),(32,32),(0,19)] := by decide

private theorem piece22 : checked node116 8 none ![(1,53),(0,53),(1,54),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece8 (by decide) (by decide)
  · exact transfer piece20 (by decide) (by decide)
  · exact transfer piece21 (by decide) (by decide)
  · trivial

private theorem piece23 : checked node117 8 (some (0,![(1,53),(0,53),(1,54),(0,54)])) ![(1,53),(0,53),(1,54),(0,0)] := endPiece (transfer piece22 (by decide) (by decide))

private theorem piece24 : checked node118 9 none ![(1,53),(0,53),(1,54),(0,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece7 (by decide) (by decide)
  · trivial
  · exact transfer piece23 (by decide) (by decide)

private theorem dead : checked node118 9 none (cap) := transfer piece24 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![8,12,14,20] : Fin 4 → ℝ) i) : 2*L ≤ 54*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<27) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node118 9 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(27/8:ℝ)*a ∨ U<(9/4:ℝ)*b ∨ U<(27/14:ℝ)*c ∨ U<(27/20:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/54) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric27

end Patrolling
