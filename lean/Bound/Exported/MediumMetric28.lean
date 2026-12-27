import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric28

private def cap : CenteredBox 4 := ![(1,55),(0,55),(1,56),(0,56)]

def pos (i : Fin 1) (j : Fin 29) : ℕ :=
  (#[#[0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,112]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[16,28,28,40]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56],
    #[19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,14,14,20]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,7,7,10]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,21,21,30]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 3 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1],![cost0,cost2,cost3],![cost0,cost3,cost2]]

private def lo : Fin 3 → Fin 3 → Fin 4 → MetricCell 28 → ℕ := ![![lo0,lo1,lo1],![lo0,lo2,lo3],![lo0,lo3,lo2]]

private def hi : Fin 3 → Fin 3 → Fin 4 → MetricCell 28 → ℕ := ![![hi0,hi1,hi1],![hi0,hi2,hi3],![hi0,hi3,hi2]]

private def angle (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 3 → ℝ := ![1/2,1/4,3/4]

private def node0 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 21 ![.empty, .empty, node1, .empty]

private def node3 : MidTree 4 := .midState node2

private def node4 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node3]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node7 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node8 : MidTree 4 := .split 3 28 node6 node7

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 18 ![.empty, node9, .empty, node1]

private def node11 : MidTree 4 := .midState node10

private def node12 : MidTree 4 := .split 3 28 node0 node7

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .endState node7

private def node15 : MidTree 4 := .ask 21 ![.empty, .empty, node13, node14]

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .midState node12

private def node18 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node19 : MidTree 4 := .endState node18

private def node20 : MidTree 4 := .midState node7

private def node21 : MidTree 4 := .split 3 35 node1 node20

private def node22 : MidTree 4 := .split 1 15 node21 node14

private def node23 : MidTree 4 := .split 0 20 node22 node22

private def node24 : MidTree 4 := .split 3 42 node23 node20

private def node25 : MidTree 4 := .split 1 23 node24 node14

private def node26 : MidTree 4 := .split 3 28 node19 node25

private def node27 : MidTree 4 := .askAt 1 20 ![.empty, .empty, node26, node20]

private def node28 : MidTree 4 := .midState node27

private def node29 : MidTree 4 := .split 1 13 node28 node14

private def node30 : MidTree 4 := .split 2 46 node29 node29

private def node31 : MidTree 4 := .split 0 16 node30 node30

private def node32 : MidTree 4 := .split 1 16 node31 node14

private def node33 : MidTree 4 := .split 2 53 node29 node29

private def node34 : MidTree 4 := .split 0 16 node33 node33

private def node35 : MidTree 4 := .split 1 16 node34 node14

private def node36 : MidTree 4 := .split 2 49 node32 node35

private def node37 : MidTree 4 := .split 0 24 node30 node30

private def node38 : MidTree 4 := .split 1 16 node37 node14

private def node39 : MidTree 4 := .split 0 24 node33 node33

private def node40 : MidTree 4 := .split 1 16 node39 node14

private def node41 : MidTree 4 := .split 2 49 node38 node40

private def node42 : MidTree 4 := .split 0 20 node36 node41

private def node43 : MidTree 4 := .split 1 22 node42 node14

private def node44 : MidTree 4 := .split 2 42 node1 node43

private def node45 : MidTree 4 := .split 1 33 node44 node14

private def node46 : MidTree 4 := .split 2 28 node1 node45

private def node47 : MidTree 4 := .askAt 1 14 ![.empty, node16, node17, node46]

private def node48 : MidTree 4 := .endState node47

private def node49 : MidTree 4 := .split 3 26 node0 node7

private def node50 : MidTree 4 := .endState node49

private def node51 : MidTree 4 := .ask 10 ![node48, .empty, node50, node14]

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .ask 19 ![.empty, node52, node1, .empty]

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 7 ![.empty, node5, node11, node54]

private def node56 : MidTree 4 := .endState node55

private def node57 : MidTree 4 := .split 1 13 node21 node14

private def node58 : MidTree 4 := .split 0 11 node57 node57

private def node59 : MidTree 4 := .split 3 42 node58 node20

private def node60 : MidTree 4 := .split 1 22 node59 node14

private def node61 : MidTree 4 := .split 0 31 node57 node57

private def node62 : MidTree 4 := .split 3 42 node61 node20

private def node63 : MidTree 4 := .split 1 22 node62 node14

private def node64 : MidTree 4 := .split 0 21 node60 node63

private def node65 : MidTree 4 := .split 3 28 node1 node64

private def node66 : MidTree 4 := .askAt 1 21 ![.empty, .empty, node65, node20]

private def node67 : MidTree 4 := .midState node66

private def node68 : MidTree 4 := .ask 7 ![.empty, node13, .empty, node1]

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node71 : MidTree 4 := .endState node70

private def node72 : MidTree 4 := .ask 14 ![.empty, .empty, node69, node71]

private def node73 : MidTree 4 := .midState node0

private def node74 : MidTree 4 := .askAt 2 14 ![.empty, .empty, node69, node73]

private def node75 : MidTree 4 := .split 3 19 node73 node14

private def node76 : MidTree 4 := .split 2 45 node75 node75

private def node77 : MidTree 4 := .split 0 32 node76 node76

private def node78 : MidTree 4 := .split 3 21 node77 node14

private def node79 : MidTree 4 := .split 0 40 node75 node75

private def node80 : MidTree 4 := .split 2 45 node79 node79

private def node81 : MidTree 4 := .split 3 21 node80 node14

private def node82 : MidTree 4 := .split 0 36 node78 node81

private def node83 : MidTree 4 := .split 2 41 node1 node82

private def node84 : MidTree 4 := .split 3 26 node83 node14

private def node85 : MidTree 4 := .split 2 33 node1 node84

private def node86 : MidTree 4 := .split 3 36 node85 node14

private def node87 : MidTree 4 := .askAt 1 7 ![.empty, node86, .empty, .empty]

private def node88 : MidTree 4 := .split 2 29 node74 node87

private def node89 : MidTree 4 := .split 3 35 node0 node88

private def node90 : MidTree 4 := .split 1 6 node89 node89

private def node91 : MidTree 4 := .split 2 22 node72 node90

private def node92 : MidTree 4 := .split 3 29 node0 node7

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .ask 7 ![.empty, node93, .empty, node1]

private def node95 : MidTree 4 := .endState node94

private def node96 : MidTree 4 := .ask 14 ![.empty, .empty, node95, node71]

private def node97 : MidTree 4 := .askAt 2 14 ![.empty, .empty, node95, node73]

private def node98 : MidTree 4 := .ask 7 ![.empty, node14, .empty, .empty]

private def node99 : MidTree 4 := .split 2 29 node97 node98

private def node100 : MidTree 4 := .split 3 33 node0 node7

private def node101 : MidTree 4 := .endState node100

private def node102 : MidTree 4 := .ask 7 ![.empty, node101, .empty, node1]

private def node103 : MidTree 4 := .endState node102

private def node104 : MidTree 4 := .ask 14 ![.empty, .empty, node103, .empty]

private def node105 : MidTree 4 := .split 3 49 node99 node104

private def node106 : MidTree 4 := .split 1 6 node105 node105

private def node107 : MidTree 4 := .split 2 22 node96 node106

private def node108 : MidTree 4 := .split 3 42 node91 node107

private def node109 : MidTree 4 := .split 1 13 node108 node7

private def node110 : MidTree 4 := .split 1 27 node109 node7

private def node111 : MidTree 4 := .split 3 28 node0 node110

private def node112 : MidTree 4 := .endState node111

private def node113 : MidTree 4 := .split 3 28 node70 node7

private def node114 : MidTree 4 := .endState node113

private def node115 : MidTree 4 := .ask 18 ![node112, node114, .empty, node1]

private def node116 : MidTree 4 := .endState node115

private def node117 : MidTree 4 := .endState node6

private def node118 : MidTree 4 := .split 3 36 node0 node7

private def node119 : MidTree 4 := .endState node118

private def node120 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, node1]

private def node121 : MidTree 4 := .midState node120

private def node122 : MidTree 4 := .ask 7 ![.empty, node119, node121, .empty]

private def node123 : MidTree 4 := .split 3 26 node73 node14

private def node124 : MidTree 4 := .split 2 28 node1 node123

private def node125 : MidTree 4 := .split 3 36 node124 node14

private def node126 : MidTree 4 := .ask 7 ![.empty, node125, node121, .empty]

private def node127 : MidTree 4 := .split 0 20 node76 node76

private def node128 : MidTree 4 := .split 3 21 node127 node14

private def node129 : MidTree 4 := .split 0 28 node75 node75

private def node130 : MidTree 4 := .split 2 45 node129 node129

private def node131 : MidTree 4 := .split 3 21 node130 node14

private def node132 : MidTree 4 := .split 0 24 node128 node131

private def node133 : MidTree 4 := .split 2 41 node1 node132

private def node134 : MidTree 4 := .split 3 26 node133 node14

private def node135 : MidTree 4 := .split 2 33 node1 node134

private def node136 : MidTree 4 := .split 3 36 node135 node14

private def node137 : MidTree 4 := .askAt 1 8 ![.empty, node136, .empty, .empty]

private def node138 : MidTree 4 := .split 2 30 node126 node137

private def node139 : MidTree 4 := .split 1 6 node138 node138

private def node140 : MidTree 4 := .ask 7 ![.empty, node14, node121, .empty]

private def node141 : MidTree 4 := .split 3 46 node139 node140

private def node142 : MidTree 4 := .split 2 25 node122 node141

private def node143 : MidTree 4 := .split 1 13 node142 node7

private def node144 : MidTree 4 := .askAt 1 0 ![.empty, .empty, .empty, node3]

private def node145 : MidTree 4 := .endState node144

private def node146 : MidTree 4 := .ask 8 ![.empty, node145, .empty, .empty]

private def node147 : MidTree 4 := .split 2 35 node143 node146

private def node148 : MidTree 4 := .split 1 27 node147 node7

private def node149 : MidTree 4 := .endState node148

private def node150 : MidTree 4 := .split 2 39 node19 node75

private def node151 : MidTree 4 := .split 0 18 node150 node150

private def node152 : MidTree 4 := .split 3 21 node151 node14

private def node153 : MidTree 4 := .split 0 26 node75 node75

private def node154 : MidTree 4 := .split 2 39 node19 node153

private def node155 : MidTree 4 := .split 3 21 node154 node14

private def node156 : MidTree 4 := .split 0 22 node152 node155

private def node157 : MidTree 4 := .split 2 47 node75 node75

private def node158 : MidTree 4 := .split 0 18 node157 node157

private def node159 : MidTree 4 := .split 3 21 node158 node14

private def node160 : MidTree 4 := .split 2 47 node153 node153

private def node161 : MidTree 4 := .split 3 21 node160 node14

private def node162 : MidTree 4 := .split 0 22 node159 node161

private def node163 : MidTree 4 := .split 2 43 node156 node162

private def node164 : MidTree 4 := .split 3 26 node163 node14

private def node165 : MidTree 4 := .split 2 35 node1 node164

private def node166 : MidTree 4 := .split 3 36 node165 node14

private def node167 : MidTree 4 := .askAt 1 7 ![.empty, node166, .empty, .empty]

private def node168 : MidTree 4 := .split 2 31 node126 node167

private def node169 : MidTree 4 := .split 1 6 node168 node168

private def node170 : MidTree 4 := .split 3 46 node169 node140

private def node171 : MidTree 4 := .split 2 24 node122 node170

private def node172 : MidTree 4 := .split 1 13 node171 node7

private def node173 : MidTree 4 := .split 3 36 node0 node172

private def node174 : MidTree 4 := .split 1 27 node173 node118

private def node175 : MidTree 4 := .endState node174

private def node176 : MidTree 4 := .split 0 25 node118 node118

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .ask 18 ![node112, node13, .empty, node1]

private def node179 : MidTree 4 := .endState node178

private def node180 : MidTree 4 := .ask 11 ![node175, node177, node179, node1]

private def node181 : MidTree 4 := .endState node180

private def node182 : MidTree 4 := .ask 12 ![node149, node14, node181, .empty]

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node183]

private def node185 : MidTree 4 := .endState node184

private def node186 : MidTree 4 := .ask 21 ![.empty, .empty, node185, .empty]

private def node187 : MidTree 4 := .endState node186

private def node188 : MidTree 4 := .split 3 31 node70 node7

private def node189 : MidTree 4 := .endState node188

private def node190 : MidTree 4 := .ask 18 ![.empty, node189, .empty, node1]

private def node191 : MidTree 4 := .midState node190

private def node192 : MidTree 4 := .ask 7 ![.empty, node119, node191, .empty]

private def node193 : MidTree 4 := .ask 7 ![.empty, node125, node191, .empty]

private def node194 : MidTree 4 := .split 2 30 node193 node137

private def node195 : MidTree 4 := .split 1 19 node194 node7

private def node196 : MidTree 4 := .ask 18 ![.empty, node119, .empty, node1]

private def node197 : MidTree 4 := .midState node196

private def node198 : MidTree 4 := .ask 7 ![.empty, node14, node197, .empty]

private def node199 : MidTree 4 := .split 3 46 node195 node198

private def node200 : MidTree 4 := .split 2 25 node192 node199

private def node201 : MidTree 4 := .split 1 12 node142 node200

private def node202 : MidTree 4 := .split 2 35 node201 node146

private def node203 : MidTree 4 := .split 1 25 node202 node7

private def node204 : MidTree 4 := .endState node203

private def node205 : MidTree 4 := .split 0 28 node118 node118

private def node206 : MidTree 4 := .endState node205

private def node207 : MidTree 4 := .ask 11 ![node175, node206, node179, node1]

private def node208 : MidTree 4 := .endState node207

private def node209 : MidTree 4 := .ask 12 ![node204, node14, node208, .empty]

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node210]

private def node212 : MidTree 4 := .endState node211

private def node213 : MidTree 4 := .ask 21 ![.empty, .empty, node212, .empty]

private def node214 : MidTree 4 := .endState node213

private def node215 : MidTree 4 := .split 1 5 node138 node138

private def node216 : MidTree 4 := .split 3 46 node215 node140

private def node217 : MidTree 4 := .split 2 25 node122 node216

private def node218 : MidTree 4 := .split 1 17 node194 node7

private def node219 : MidTree 4 := .split 3 46 node218 node198

private def node220 : MidTree 4 := .split 2 25 node192 node219

private def node221 : MidTree 4 := .split 1 11 node217 node220

private def node222 : MidTree 4 := .split 2 35 node221 node146

private def node223 : MidTree 4 := .split 1 23 node222 node7

private def node224 : MidTree 4 := .endState node223

private def node225 : MidTree 4 := .ask 12 ![node224, node14, node208, .empty]

private def node226 : MidTree 4 := .endState node225

private def node227 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node226]

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .ask 21 ![.empty, .empty, node228, .empty]

private def node230 : MidTree 4 := .endState node229

private def node231 : MidTree 4 := .ask 14 ![.empty, node13, node69, node1]

private def node232 : MidTree 4 := .endState node231

private def node233 : MidTree 4 := .ask 18 ![node232, node93, .empty, node1]

private def node234 : MidTree 4 := .endState node233

private def node235 : MidTree 4 := .ask 7 ![.empty, node14, node234, .empty]

private def node236 : MidTree 4 := .endState node235

private def node237 : MidTree 4 := .ask 21 ![.empty, .empty, node212, node236]

private def node238 : MidTree 4 := .midState node237

private def node239 : MidTree 4 := .split 0 31 node230 node238

private def node240 : MidTree 4 := .split 2 41 node1 node239

private def node241 : MidTree 4 := .ask 12 ![node149, node14, node208, .empty]

private def node242 : MidTree 4 := .endState node241

private def node243 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node242]

private def node244 : MidTree 4 := .endState node243

private def node245 : MidTree 4 := .ask 21 ![.empty, .empty, node244, node236]

private def node246 : MidTree 4 := .midState node245

private def node247 : MidTree 4 := .split 0 31 node214 node246

private def node248 : MidTree 4 := .split 2 41 node1 node247

private def node249 : MidTree 4 := .split 1 5 node240 node248

private def node250 : MidTree 4 := .split 0 27 node214 node249

private def node251 : MidTree 4 := .endState node98

private def node252 : MidTree 4 := .ask 21 ![.empty, .empty, node212, node251]

private def node253 : MidTree 4 := .midState node252

private def node254 : MidTree 4 := .split 0 31 node230 node253

private def node255 : MidTree 4 := .split 2 51 node254 node254

private def node256 : MidTree 4 := .ask 21 ![.empty, .empty, node244, node251]

private def node257 : MidTree 4 := .midState node256

private def node258 : MidTree 4 := .split 0 31 node214 node257

private def node259 : MidTree 4 := .split 2 51 node258 node258

private def node260 : MidTree 4 := .split 1 5 node255 node259

private def node261 : MidTree 4 := .split 0 27 node214 node260

private def node262 : MidTree 4 := .split 2 46 node250 node261

private def node263 : MidTree 4 := .ask 21 ![.empty, .empty, node244, .empty]

private def node264 : MidTree 4 := .endState node263

private def node265 : MidTree 4 := .split 0 31 node264 node246

private def node266 : MidTree 4 := .split 1 15 node265 node14

private def node267 : MidTree 4 := .split 2 41 node1 node266

private def node268 : MidTree 4 := .split 0 27 node264 node267

private def node269 : MidTree 4 := .split 0 31 node264 node257

private def node270 : MidTree 4 := .split 2 51 node269 node269

private def node271 : MidTree 4 := .split 1 15 node270 node14

private def node272 : MidTree 4 := .split 0 27 node264 node271

private def node273 : MidTree 4 := .split 2 46 node268 node272

private def node274 : MidTree 4 := .split 1 10 node262 node273

private def node275 : MidTree 4 := .split 0 18 node187 node274

private def node276 : MidTree 4 := .split 2 35 node117 node275

private def node277 : MidTree 4 := .split 1 20 node276 node14

private def node278 : MidTree 4 := .askAt 2 11 ![node56, node67, node116, node277]

private def node279 : MidTree 4 := .ask 10 ![.empty, .empty, node13, node14]

private def node280 : MidTree 4 := .midState node279

private def node281 : MidTree 4 := .midState node98

private def node282 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node281]

private def node283 : MidTree 4 := .endState node282

private def node284 : MidTree 4 := .ask 21 ![.empty, node280, node283, node236]

private def node285 : MidTree 4 := .endState node284

private def node286 : MidTree 4 := .split 3 23 node0 node7

private def node287 : MidTree 4 := .endState node286

private def node288 : MidTree 4 := .ask 21 ![.empty, .empty, node287, node14]

private def node289 : MidTree 4 := .endState node288

private def node290 : MidTree 4 := .ask 14 ![.empty, node289, .empty, .empty]

private def node291 : MidTree 4 := .ask 21 ![.empty, .empty, node50, node14]

private def node292 : MidTree 4 := .endState node291

private def node293 : MidTree 4 := .ask 14 ![.empty, node292, .empty, node14]

private def node294 : MidTree 4 := .split 1 27 node2 node293

private def node295 : MidTree 4 := .split 3 7 node290 node294

private def node296 : MidTree 4 := .split 1 34 node295 node293

private def node297 : MidTree 4 := .split 2 42 node0 node296

private def node298 : MidTree 4 := .split 1 24 node21 node14

private def node299 : MidTree 4 := .split 3 23 node1 node298

private def node300 : MidTree 4 := .askAt 1 21 ![.empty, .empty, node299, node20]

private def node301 : MidTree 4 := .ask 14 ![.empty, node16, .empty, node14]

private def node302 : MidTree 4 := .split 1 27 node300 node301

private def node303 : MidTree 4 := .split 1 34 node302 node301

private def node304 : MidTree 4 := .split 2 42 node0 node303

private def node305 : MidTree 4 := .split 3 14 node297 node304

private def node306 : MidTree 4 := .split 2 28 node0 node305

private def node307 : MidTree 4 := .split 3 28 node306 node7

private def node308 : MidTree 4 := .endState node307

private def node309 : MidTree 4 := .ask 10 ![node308, .empty, node13, node14]

private def node310 : MidTree 4 := .endState node309

private def node311 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node312 : MidTree 4 := .endState node311

private def node313 : MidTree 4 := .split 3 20 node73 node14

private def node314 : MidTree 4 := .split 0 16 node313 node313

private def node315 : MidTree 4 := .split 2 41 node1 node314

private def node316 : MidTree 4 := .split 0 19 node313 node313

private def node317 : MidTree 4 := .split 2 41 node1 node316

private def node318 : MidTree 4 := .split 0 17 node315 node317

private def node319 : MidTree 4 := .split 3 18 node73 node318

private def node320 : MidTree 4 := .split 2 39 node19 node319

private def node321 : MidTree 4 := .split 0 22 node313 node313

private def node322 : MidTree 4 := .split 2 41 node1 node321

private def node323 : MidTree 4 := .split 2 41 node1 node313

private def node324 : MidTree 4 := .split 0 23 node322 node323

private def node325 : MidTree 4 := .split 3 18 node73 node324

private def node326 : MidTree 4 := .split 2 39 node19 node325

private def node327 : MidTree 4 := .split 0 20 node320 node326

private def node328 : MidTree 4 := .split 3 21 node327 node14

private def node329 : MidTree 4 := .split 2 45 node314 node314

private def node330 : MidTree 4 := .split 2 45 node316 node316

private def node331 : MidTree 4 := .split 0 17 node329 node330

private def node332 : MidTree 4 := .split 3 18 node73 node331

private def node333 : MidTree 4 := .split 2 49 node314 node314

private def node334 : MidTree 4 := .split 2 49 node316 node316

private def node335 : MidTree 4 := .split 0 17 node333 node334

private def node336 : MidTree 4 := .split 3 18 node73 node335

private def node337 : MidTree 4 := .split 2 47 node332 node336

private def node338 : MidTree 4 := .split 2 45 node321 node321

private def node339 : MidTree 4 := .split 2 45 node313 node313

private def node340 : MidTree 4 := .split 0 23 node338 node339

private def node341 : MidTree 4 := .split 3 18 node73 node340

private def node342 : MidTree 4 := .split 2 49 node321 node321

private def node343 : MidTree 4 := .split 2 49 node313 node313

private def node344 : MidTree 4 := .split 0 23 node342 node343

private def node345 : MidTree 4 := .split 3 18 node73 node344

private def node346 : MidTree 4 := .split 2 47 node341 node345

private def node347 : MidTree 4 := .split 0 20 node337 node346

private def node348 : MidTree 4 := .split 3 21 node347 node14

private def node349 : MidTree 4 := .split 2 43 node328 node348

private def node350 : MidTree 4 := .split 0 27 node313 node313

private def node351 : MidTree 4 := .split 2 41 node1 node350

private def node352 : MidTree 4 := .split 0 28 node351 node323

private def node353 : MidTree 4 := .split 3 18 node73 node352

private def node354 : MidTree 4 := .split 2 39 node19 node353

private def node355 : MidTree 4 := .split 0 32 node313 node313

private def node356 : MidTree 4 := .split 2 41 node1 node355

private def node357 : MidTree 4 := .split 0 33 node356 node323

private def node358 : MidTree 4 := .split 3 18 node73 node357

private def node359 : MidTree 4 := .split 2 39 node19 node358

private def node360 : MidTree 4 := .split 0 30 node354 node359

private def node361 : MidTree 4 := .split 3 21 node360 node14

private def node362 : MidTree 4 := .split 2 45 node350 node350

private def node363 : MidTree 4 := .split 0 28 node362 node339

private def node364 : MidTree 4 := .split 3 18 node73 node363

private def node365 : MidTree 4 := .split 2 49 node350 node350

private def node366 : MidTree 4 := .split 0 28 node365 node343

private def node367 : MidTree 4 := .split 3 18 node73 node366

private def node368 : MidTree 4 := .split 2 47 node364 node367

private def node369 : MidTree 4 := .split 2 45 node355 node355

private def node370 : MidTree 4 := .split 0 33 node369 node339

private def node371 : MidTree 4 := .split 3 18 node73 node370

private def node372 : MidTree 4 := .split 2 49 node355 node355

private def node373 : MidTree 4 := .split 0 33 node372 node343

private def node374 : MidTree 4 := .split 3 18 node73 node373

private def node375 : MidTree 4 := .split 2 47 node371 node374

private def node376 : MidTree 4 := .split 0 30 node368 node375

private def node377 : MidTree 4 := .split 3 21 node376 node14

private def node378 : MidTree 4 := .split 2 43 node361 node377

private def node379 : MidTree 4 := .split 0 25 node349 node378

private def node380 : MidTree 4 := .split 3 14 node73 node379

private def node381 : MidTree 4 := .split 2 34 node312 node380

private def node382 : MidTree 4 := .split 0 37 node313 node313

private def node383 : MidTree 4 := .split 2 41 node1 node382

private def node384 : MidTree 4 := .split 0 38 node383 node323

private def node385 : MidTree 4 := .split 3 18 node73 node384

private def node386 : MidTree 4 := .split 2 39 node19 node385

private def node387 : MidTree 4 := .split 0 42 node313 node313

private def node388 : MidTree 4 := .split 2 41 node1 node387

private def node389 : MidTree 4 := .split 0 43 node388 node323

private def node390 : MidTree 4 := .split 3 18 node73 node389

private def node391 : MidTree 4 := .split 2 39 node19 node390

private def node392 : MidTree 4 := .split 0 40 node386 node391

private def node393 : MidTree 4 := .split 3 21 node392 node14

private def node394 : MidTree 4 := .split 2 45 node382 node382

private def node395 : MidTree 4 := .split 0 38 node394 node339

private def node396 : MidTree 4 := .split 3 18 node73 node395

private def node397 : MidTree 4 := .split 2 49 node382 node382

private def node398 : MidTree 4 := .split 0 38 node397 node343

private def node399 : MidTree 4 := .split 3 18 node73 node398

private def node400 : MidTree 4 := .split 2 47 node396 node399

private def node401 : MidTree 4 := .split 2 45 node387 node387

private def node402 : MidTree 4 := .split 0 43 node401 node339

private def node403 : MidTree 4 := .split 3 18 node73 node402

private def node404 : MidTree 4 := .split 2 49 node387 node387

private def node405 : MidTree 4 := .split 0 43 node404 node343

private def node406 : MidTree 4 := .split 3 18 node73 node405

private def node407 : MidTree 4 := .split 2 47 node403 node406

private def node408 : MidTree 4 := .split 0 40 node400 node407

private def node409 : MidTree 4 := .split 3 21 node408 node14

private def node410 : MidTree 4 := .split 2 43 node393 node409

private def node411 : MidTree 4 := .split 0 47 node313 node313

private def node412 : MidTree 4 := .split 2 41 node1 node411

private def node413 : MidTree 4 := .split 0 48 node412 node323

private def node414 : MidTree 4 := .split 3 18 node73 node413

private def node415 : MidTree 4 := .split 2 39 node1 node414

private def node416 : MidTree 4 := .split 0 52 node313 node313

private def node417 : MidTree 4 := .split 2 41 node1 node416

private def node418 : MidTree 4 := .split 0 53 node417 node323

private def node419 : MidTree 4 := .split 3 18 node73 node418

private def node420 : MidTree 4 := .split 2 39 node1 node419

private def node421 : MidTree 4 := .split 0 50 node415 node420

private def node422 : MidTree 4 := .split 3 21 node421 node14

private def node423 : MidTree 4 := .split 2 45 node411 node411

private def node424 : MidTree 4 := .split 0 48 node423 node339

private def node425 : MidTree 4 := .split 3 18 node73 node424

private def node426 : MidTree 4 := .split 2 49 node411 node411

private def node427 : MidTree 4 := .split 0 48 node426 node343

private def node428 : MidTree 4 := .split 3 18 node73 node427

private def node429 : MidTree 4 := .split 2 47 node425 node428

private def node430 : MidTree 4 := .split 2 45 node416 node416

private def node431 : MidTree 4 := .split 0 53 node430 node339

private def node432 : MidTree 4 := .split 3 18 node73 node431

private def node433 : MidTree 4 := .split 2 49 node416 node416

private def node434 : MidTree 4 := .split 0 53 node433 node343

private def node435 : MidTree 4 := .split 3 18 node73 node434

private def node436 : MidTree 4 := .split 2 47 node432 node435

private def node437 : MidTree 4 := .split 0 50 node429 node436

private def node438 : MidTree 4 := .split 3 21 node437 node14

private def node439 : MidTree 4 := .split 2 43 node422 node438

private def node440 : MidTree 4 := .split 0 45 node410 node439

private def node441 : MidTree 4 := .split 3 14 node73 node440

private def node442 : MidTree 4 := .split 2 34 node1 node441

private def node443 : MidTree 4 := .split 0 35 node381 node442

private def node444 : MidTree 4 := .split 3 28 node443 node14

private def node445 : MidTree 4 := .askAt 1 7 ![.empty, node444, .empty, node73]

private def node446 : MidTree 4 := .midState node445

private def node447 : MidTree 4 := .askAt 1 28 ![.empty, .empty, .empty, node281]

private def node448 : MidTree 4 := .endState node447

private def node449 : MidTree 4 := .ask 20 ![.empty, .empty, node448, .empty]

private def node450 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, node14]

private def node451 : MidTree 4 := .midState node450

private def node452 : MidTree 4 := .ask 21 ![.empty, node451, node1, .empty]

private def node453 : MidTree 4 := .split 3 36 node1 node20

private def node454 : MidTree 4 := .split 1 8 node453 node453

private def node455 : MidTree 4 := .split 0 26 node454 node454

private def node456 : MidTree 4 := .split 3 37 node455 node20

private def node457 : MidTree 4 := .split 0 26 node453 node453

private def node458 : MidTree 4 := .split 3 37 node457 node20

private def node459 : MidTree 4 := .split 1 9 node456 node458

private def node460 : MidTree 4 := .split 0 30 node454 node454

private def node461 : MidTree 4 := .split 3 37 node460 node20

private def node462 : MidTree 4 := .split 0 30 node453 node453

private def node463 : MidTree 4 := .split 3 37 node462 node20

private def node464 : MidTree 4 := .split 1 9 node461 node463

private def node465 : MidTree 4 := .split 0 28 node459 node464

private def node466 : MidTree 4 := .split 1 13 node453 node14

private def node467 : MidTree 4 := .split 0 26 node466 node466

private def node468 : MidTree 4 := .split 3 37 node467 node20

private def node469 : MidTree 4 := .split 0 30 node466 node466

private def node470 : MidTree 4 := .split 3 37 node469 node20

private def node471 : MidTree 4 := .split 0 28 node468 node470

private def node472 : MidTree 4 := .split 1 11 node465 node471

private def node473 : MidTree 4 := .split 3 34 node19 node472

private def node474 : MidTree 4 := .split 0 34 node454 node454

private def node475 : MidTree 4 := .split 3 37 node474 node20

private def node476 : MidTree 4 := .split 0 34 node453 node453

private def node477 : MidTree 4 := .split 3 37 node476 node20

private def node478 : MidTree 4 := .split 1 9 node475 node477

private def node479 : MidTree 4 := .split 0 38 node454 node454

private def node480 : MidTree 4 := .split 3 37 node479 node20

private def node481 : MidTree 4 := .split 0 38 node453 node453

private def node482 : MidTree 4 := .split 3 37 node481 node20

private def node483 : MidTree 4 := .split 1 9 node480 node482

private def node484 : MidTree 4 := .split 0 36 node478 node483

private def node485 : MidTree 4 := .split 0 34 node466 node466

private def node486 : MidTree 4 := .split 3 37 node485 node20

private def node487 : MidTree 4 := .split 1 13 node481 node14

private def node488 : MidTree 4 := .split 3 37 node487 node20

private def node489 : MidTree 4 := .split 0 36 node486 node488

private def node490 : MidTree 4 := .split 1 11 node484 node489

private def node491 : MidTree 4 := .split 3 34 node19 node490

private def node492 : MidTree 4 := .split 0 32 node473 node491

private def node493 : MidTree 4 := .split 1 15 node492 node14

private def node494 : MidTree 4 := .split 3 29 node19 node493

private def node495 : MidTree 4 := .split 1 23 node494 node14

private def node496 : MidTree 4 := .split 3 19 node19 node495

private def node497 : MidTree 4 := .askAt 1 20 ![.empty, .empty, node496, .empty]

private def node498 : MidTree 4 := .split 3 29 node1 node20

private def node499 : MidTree 4 := .split 1 29 node498 node14

private def node500 : MidTree 4 := .split 3 19 node1 node499

private def node501 : MidTree 4 := .ask 21 ![.empty, node451, node500, .empty]

private def node502 : MidTree 4 := .split 1 26 node497 node501

private def node503 : MidTree 4 := .split 2 49 node502 node502

private def node504 : MidTree 4 := .split 3 9 node452 node503

private def node505 : MidTree 4 := .split 3 19 node0 node7

private def node506 : MidTree 4 := .endState node505

private def node507 : MidTree 4 := .ask 21 ![.empty, node451, node506, .empty]

private def node508 : MidTree 4 := .split 1 31 node504 node507

private def node509 : MidTree 4 := .split 2 42 node0 node508

private def node510 : MidTree 4 := .split 1 20 node449 node509

private def node511 : MidTree 4 := .split 2 28 node0 node510

private def node512 : MidTree 4 := .endState node511

private def node513 : MidTree 4 := .split 1 6 node453 node453

private def node514 : MidTree 4 := .split 0 28 node513 node513

private def node515 : MidTree 4 := .split 3 37 node514 node20

private def node516 : MidTree 4 := .split 0 28 node453 node453

private def node517 : MidTree 4 := .split 3 37 node516 node20

private def node518 : MidTree 4 := .split 1 7 node515 node517

private def node519 : MidTree 4 := .split 0 32 node513 node513

private def node520 : MidTree 4 := .split 3 37 node519 node20

private def node521 : MidTree 4 := .split 0 32 node453 node453

private def node522 : MidTree 4 := .split 3 37 node521 node20

private def node523 : MidTree 4 := .split 1 7 node520 node522

private def node524 : MidTree 4 := .split 0 30 node518 node523

private def node525 : MidTree 4 := .split 1 11 node453 node453

private def node526 : MidTree 4 := .split 0 28 node525 node525

private def node527 : MidTree 4 := .split 3 37 node526 node20

private def node528 : MidTree 4 := .split 0 32 node525 node525

private def node529 : MidTree 4 := .split 3 37 node528 node20

private def node530 : MidTree 4 := .split 0 30 node527 node529

private def node531 : MidTree 4 := .split 1 9 node524 node530

private def node532 : MidTree 4 := .split 3 34 node1 node531

private def node533 : MidTree 4 := .split 0 36 node513 node513

private def node534 : MidTree 4 := .split 3 37 node533 node20

private def node535 : MidTree 4 := .split 0 36 node453 node453

private def node536 : MidTree 4 := .split 3 37 node535 node20

private def node537 : MidTree 4 := .split 1 7 node534 node536

private def node538 : MidTree 4 := .split 0 40 node513 node513

private def node539 : MidTree 4 := .split 3 37 node538 node20

private def node540 : MidTree 4 := .split 0 40 node453 node453

private def node541 : MidTree 4 := .split 3 37 node540 node20

private def node542 : MidTree 4 := .split 1 7 node539 node541

private def node543 : MidTree 4 := .split 0 38 node537 node542

private def node544 : MidTree 4 := .split 0 36 node525 node525

private def node545 : MidTree 4 := .split 3 37 node544 node20

private def node546 : MidTree 4 := .split 1 11 node540 node540

private def node547 : MidTree 4 := .split 3 37 node546 node20

private def node548 : MidTree 4 := .split 0 38 node545 node547

private def node549 : MidTree 4 := .split 1 9 node543 node548

private def node550 : MidTree 4 := .split 3 34 node1 node549

private def node551 : MidTree 4 := .split 0 34 node532 node550

private def node552 : MidTree 4 := .split 1 13 node551 node14

private def node553 : MidTree 4 := .split 3 29 node1 node552

private def node554 : MidTree 4 := .split 1 22 node553 node14

private def node555 : MidTree 4 := .split 3 19 node1 node554

private def node556 : MidTree 4 := .askAt 1 21 ![.empty, .empty, node555, .empty]

private def node557 : MidTree 4 := .split 1 25 node556 node501

private def node558 : MidTree 4 := .split 3 9 node452 node557

private def node559 : MidTree 4 := .split 1 32 node558 node507

private def node560 : MidTree 4 := .split 2 42 node0 node559

private def node561 : MidTree 4 := .split 3 19 node560 node7

private def node562 : MidTree 4 := .split 2 28 node505 node561

private def node563 : MidTree 4 := .endState node562

private def node564 : MidTree 4 := .split 0 28 node505 node505

private def node565 : MidTree 4 := .endState node564

private def node566 : MidTree 4 := .ask 17 ![node563, node310, node565, node14]

private def node567 : MidTree 4 := .endState node566

private def node568 : MidTree 4 := .ask 16 ![node512, node567, node1, .empty]

private def node569 : MidTree 4 := .endState node568

private def node570 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node569]

private def node571 : MidTree 4 := .endState node570

private def node572 : MidTree 4 := .endState node2

private def node573 : MidTree 4 := .ask 7 ![.empty, node571, .empty, node572]

private def node574 : MidTree 4 := .midState node573

private def node575 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node572]

private def node576 : MidTree 4 := .endState node575

private def node577 : MidTree 4 := .split 0 23 node574 node576

private def node578 : MidTree 4 := .ask 7 ![.empty, node571, .empty, .empty]

private def node579 : MidTree 4 := .endState node578

private def node580 : MidTree 4 := .split 0 23 node574 node579

private def node581 : MidTree 4 := .split 1 2 node577 node580

private def node582 : MidTree 4 := .split 0 25 node581 node579

private def node583 : MidTree 4 := .split 2 41 node1 node582

private def node584 : MidTree 4 := .split 0 25 node580 node579

private def node585 : MidTree 4 := .split 2 41 node1 node584

private def node586 : MidTree 4 := .split 1 5 node583 node585

private def node587 : MidTree 4 := .split 0 29 node586 node579

private def node588 : MidTree 4 := .ask 10 ![.empty, .empty, node506, node14]

private def node589 : MidTree 4 := .midState node588

private def node590 : MidTree 4 := .ask 21 ![.empty, node589, node1, .empty]

private def node591 : MidTree 4 := .split 3 24 node0 node7

private def node592 : MidTree 4 := .endState node591

private def node593 : MidTree 4 := .ask 10 ![.empty, .empty, node592, node14]

private def node594 : MidTree 4 := .midState node593

private def node595 : MidTree 4 := .ask 21 ![.empty, node594, node500, .empty]

private def node596 : MidTree 4 := .split 1 26 node497 node595

private def node597 : MidTree 4 := .split 2 37 node70 node596

private def node598 : MidTree 4 := .split 3 9 node590 node597

private def node599 : MidTree 4 := .ask 21 ![.empty, node594, node506, .empty]

private def node600 : MidTree 4 := .split 1 31 node598 node599

private def node601 : MidTree 4 := .split 2 50 node502 node502

private def node602 : MidTree 4 := .split 3 9 node452 node601

private def node603 : MidTree 4 := .split 1 31 node602 node507

private def node604 : MidTree 4 := .split 2 43 node600 node603

private def node605 : MidTree 4 := .split 1 20 node449 node604

private def node606 : MidTree 4 := .split 2 30 node0 node605

private def node607 : MidTree 4 := .endState node606

private def node608 : MidTree 4 := .ask 16 ![node607, node567, node1, .empty]

private def node609 : MidTree 4 := .endState node608

private def node610 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node609]

private def node611 : MidTree 4 := .endState node610

private def node612 : MidTree 4 := .ask 7 ![.empty, node611, .empty, .empty]

private def node613 : MidTree 4 := .endState node612

private def node614 : MidTree 4 := .split 0 23 node574 node613

private def node615 : MidTree 4 := .split 1 2 node577 node614

private def node616 : MidTree 4 := .split 0 25 node615 node613

private def node617 : MidTree 4 := .split 2 38 node70 node596

private def node618 : MidTree 4 := .split 3 9 node590 node617

private def node619 : MidTree 4 := .split 1 31 node618 node599

private def node620 : MidTree 4 := .split 2 44 node619 node603

private def node621 : MidTree 4 := .split 1 20 node449 node620

private def node622 : MidTree 4 := .split 2 31 node0 node621

private def node623 : MidTree 4 := .endState node622

private def node624 : MidTree 4 := .ask 16 ![node623, node567, node1, .empty]

private def node625 : MidTree 4 := .endState node624

private def node626 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node625]

private def node627 : MidTree 4 := .endState node626

private def node628 : MidTree 4 := .ask 7 ![.empty, node627, .empty, node572]

private def node629 : MidTree 4 := .midState node628

private def node630 : MidTree 4 := .split 0 23 node629 node576

private def node631 : MidTree 4 := .split 2 39 node18 node596

private def node632 : MidTree 4 := .split 3 9 node590 node631

private def node633 : MidTree 4 := .split 1 31 node632 node599

private def node634 : MidTree 4 := .split 3 9 node452 node502

private def node635 : MidTree 4 := .split 1 31 node634 node507

private def node636 : MidTree 4 := .split 2 45 node633 node635

private def node637 : MidTree 4 := .split 1 20 node449 node636

private def node638 : MidTree 4 := .split 2 33 node0 node637

private def node639 : MidTree 4 := .endState node638

private def node640 : MidTree 4 := .ask 16 ![node639, node567, node1, .empty]

private def node641 : MidTree 4 := .endState node640

private def node642 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node641]

private def node643 : MidTree 4 := .endState node642

private def node644 : MidTree 4 := .ask 7 ![.empty, node643, .empty, .empty]

private def node645 : MidTree 4 := .endState node644

private def node646 : MidTree 4 := .split 0 23 node629 node645

private def node647 : MidTree 4 := .split 1 2 node630 node646

private def node648 : MidTree 4 := .split 0 25 node647 node645

private def node649 : MidTree 4 := .split 2 51 node616 node648

private def node650 : MidTree 4 := .split 0 25 node614 node613

private def node651 : MidTree 4 := .split 0 25 node646 node645

private def node652 : MidTree 4 := .split 2 51 node650 node651

private def node653 : MidTree 4 := .split 1 5 node649 node652

private def node654 : MidTree 4 := .split 0 29 node653 node613

private def node655 : MidTree 4 := .split 2 46 node587 node654

private def node656 : MidTree 4 := .ask 14 ![.empty, node16, node13, node14]

private def node657 : MidTree 4 := .endState node656

private def node658 : MidTree 4 := .ask 10 ![node657, .empty, node50, node14]

private def node659 : MidTree 4 := .endState node658

private def node660 : MidTree 4 := .ask 21 ![.empty, node659, node1, .empty]

private def node661 : MidTree 4 := .endState node660

private def node662 : MidTree 4 := .ask 7 ![.empty, node571, .empty, node661]

private def node663 : MidTree 4 := .midState node662

private def node664 : MidTree 4 := .split 0 23 node663 node579

private def node665 : MidTree 4 := .split 0 25 node664 node579

private def node666 : MidTree 4 := .split 1 15 node665 node14

private def node667 : MidTree 4 := .split 2 41 node1 node666

private def node668 : MidTree 4 := .split 0 29 node667 node579

private def node669 : MidTree 4 := .split 0 23 node663 node613

private def node670 : MidTree 4 := .split 0 25 node669 node613

private def node671 : MidTree 4 := .ask 7 ![.empty, node627, .empty, node661]

private def node672 : MidTree 4 := .midState node671

private def node673 : MidTree 4 := .split 0 23 node672 node645

private def node674 : MidTree 4 := .split 0 25 node673 node645

private def node675 : MidTree 4 := .split 2 51 node670 node674

private def node676 : MidTree 4 := .split 1 15 node675 node14

private def node677 : MidTree 4 := .split 0 29 node676 node613

private def node678 : MidTree 4 := .split 2 46 node668 node677

private def node679 : MidTree 4 := .split 1 10 node655 node678

private def node680 : MidTree 4 := .split 0 31 node505 node505

private def node681 : MidTree 4 := .endState node680

private def node682 : MidTree 4 := .ask 17 ![node563, node310, node681, node14]

private def node683 : MidTree 4 := .endState node682

private def node684 : MidTree 4 := .ask 16 ![node512, node683, node1, .empty]

private def node685 : MidTree 4 := .endState node684

private def node686 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node685]

private def node687 : MidTree 4 := .endState node686

private def node688 : MidTree 4 := .ask 7 ![.empty, node687, .empty, .empty]

private def node689 : MidTree 4 := .endState node688

private def node690 : MidTree 4 := .split 0 38 node679 node689

private def node691 : MidTree 4 := .split 2 35 node1 node690

private def node692 : MidTree 4 := .split 1 20 node691 node14

private def node693 : MidTree 4 := .askAt 2 17 ![node285, node310, node446, node692]

private def node694 : MidTree 4 := .split 0 28 node278 node693

private def node695 : MidTree 4 := .split 2 28 node0 node694

private def node696 : MidTree 4 := .ask 20 ![.empty, .empty, node448, node251]

private def node697 : MidTree 4 := .split 3 32 node1 node20

private def node698 : MidTree 4 := .split 1 31 node697 node14

private def node699 : MidTree 4 := .split 3 21 node1 node698

private def node700 : MidTree 4 := .ask 21 ![.empty, node451, node699, node20]

private def node701 : MidTree 4 := .split 1 25 node696 node700

private def node702 : MidTree 4 := .split 3 11 node452 node701

private def node703 : MidTree 4 := .split 2 42 node0 node702

private def node704 : MidTree 4 := .split 3 21 node0 node7

private def node705 : MidTree 4 := .endState node704

private def node706 : MidTree 4 := .ask 10 ![.empty, .empty, node705, node14]

private def node707 : MidTree 4 := .split 1 35 node703 node706

private def node708 : MidTree 4 := .split 3 23 node707 node7

private def node709 : MidTree 4 := .split 2 28 node286 node708

private def node710 : MidTree 4 := .endState node709

private def node711 : MidTree 4 := .midState node706

private def node712 : MidTree 4 := .ask 21 ![.empty, node711, node1, .empty]

private def node713 : MidTree 4 := .split 1 22 node21 node14

private def node714 : MidTree 4 := .split 3 23 node1 node713

private def node715 : MidTree 4 := .askAt 1 21 ![.empty, .empty, node714, node20]

private def node716 : MidTree 4 := .split 1 29 node21 node14

private def node717 : MidTree 4 := .split 3 23 node1 node716

private def node718 : MidTree 4 := .ask 21 ![.empty, node451, node717, node20]

private def node719 : MidTree 4 := .split 1 25 node715 node718

private def node720 : MidTree 4 := .ask 21 ![.empty, node451, node287, node14]

private def node721 : MidTree 4 := .split 1 32 node719 node720

private def node722 : MidTree 4 := .split 2 42 node0 node721

private def node723 : MidTree 4 := .split 3 14 node712 node722

private def node724 : MidTree 4 := .split 2 28 node0 node723

private def node725 : MidTree 4 := .split 3 28 node724 node7

private def node726 : MidTree 4 := .endState node725

private def node727 : MidTree 4 := .ask 17 ![node726, node310, node13, node14]

private def node728 : MidTree 4 := .endState node727

private def node729 : MidTree 4 := .split 0 28 node286 node286

private def node730 : MidTree 4 := .endState node729

private def node731 : MidTree 4 := .ask 16 ![node710, node728, node730, node14]

private def node732 : MidTree 4 := .split 1 27 node695 node731

private def node733 : MidTree 4 := .midState node18

private def node734 : MidTree 4 := .split 3 23 node733 node14

private def node735 : MidTree 4 := .split 2 27 node19 node734

private def node736 : MidTree 4 := .split 3 34 node735 node14

private def node737 : MidTree 4 := .ask 7 ![.empty, node736, node121, node733]

private def node738 : MidTree 4 := .split 2 31 node737 node447

private def node739 : MidTree 4 := .split 3 29 node6 node7

private def node740 : MidTree 4 := .endState node739

private def node741 : MidTree 4 := .ask 18 ![.empty, node740, .empty, node1]

private def node742 : MidTree 4 := .midState node741

private def node743 : MidTree 4 := .ask 7 ![.empty, node736, node742, node733]

private def node744 : MidTree 4 := .split 2 31 node743 node447

private def node745 : MidTree 4 := .split 1 10 node738 node744

private def node746 : MidTree 4 := .split 3 35 node0 node7

private def node747 : MidTree 4 := .endState node746

private def node748 : MidTree 4 := .ask 18 ![.empty, node747, .empty, node1]

private def node749 : MidTree 4 := .midState node748

private def node750 : MidTree 4 := .ask 7 ![.empty, node14, node749, .empty]

private def node751 : MidTree 4 := .split 3 44 node745 node750

private def node752 : MidTree 4 := .split 2 21 node120 node751

private def node753 : MidTree 4 := .split 1 20 node752 node7

private def node754 : MidTree 4 := .split 3 32 node0 node753

private def node755 : MidTree 4 := .endState node754

private def node756 : MidTree 4 := .split 3 32 node0 node7

private def node757 : MidTree 4 := .split 0 28 node756 node756

private def node758 : MidTree 4 := .endState node757

private def node759 : MidTree 4 := .split 3 32 node70 node7

private def node760 : MidTree 4 := .endState node759

private def node761 : MidTree 4 := .ask 7 ![.empty, node760, node121, node71]

private def node762 : MidTree 4 := .split 3 35 node0 node168

private def node763 : MidTree 4 := .split 1 6 node762 node762

private def node764 : MidTree 4 := .split 2 24 node761 node763

private def node765 : MidTree 4 := .split 3 42 node764 node140

private def node766 : MidTree 4 := .split 1 13 node765 node7

private def node767 : MidTree 4 := .split 1 27 node766 node7

private def node768 : MidTree 4 := .split 3 28 node0 node767

private def node769 : MidTree 4 := .endState node768

private def node770 : MidTree 4 := .ask 11 ![node769, node13, node179, node1]

private def node771 : MidTree 4 := .endState node770

private def node772 : MidTree 4 := .ask 12 ![node755, node758, node771, node1]

private def node773 : MidTree 4 := .split 2 28 node772 node694

private def node774 : MidTree 4 := .split 1 27 node773 node7

private def node775 : MidTree 4 := .split 3 28 node732 node774

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 28 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 28)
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
private theorem piece0 : checked node0 9 none ![(1,55),(0,27),(1,28),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node5 7 (some (0,![(19,25),(0,49),(7,56),(0,56)])) ![(15,29),(14,14),(1,56),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node11 7 (some (0,![(19,25),(0,49),(7,56),(0,56)])) ![(15,29),(0,55),(14,14),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node16 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(28,28),(1,56),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node17 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,55),(28,28),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node1 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,55),(1,28),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node1 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,33),(29,42),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node30 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,16),(11,16),(43,49),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node30 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(17,20),(11,16),(43,49),(28,28)] := by decide

private theorem piece9 : checked node31 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(11,16),(43,49),(28,28)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece10 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(17,22),(43,49),(28,28)] := by decide

private theorem piece11 : checked node32 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(11,22),(43,49),(28,28)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece12 : checked node33 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,16),(11,16),(50,56),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece13 : checked node33 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(17,20),(11,16),(50,56),(28,28)] := by decide

private theorem piece14 : checked node34 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(11,16),(50,56),(28,28)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece15 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(17,22),(50,56),(28,28)] := by decide

private theorem piece16 : checked node35 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(11,22),(50,56),(28,28)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

private theorem piece17 : checked node36 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,20),(11,22),(43,56),(28,28)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece18 : checked node30 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,24),(11,16),(43,49),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node30 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(25,27),(11,16),(43,49),(28,28)] := by decide

private theorem piece20 : checked node37 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(11,16),(43,49),(28,28)] := splitPiece (transfer piece18 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece21 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(17,22),(43,49),(28,28)] := by decide

private theorem piece22 : checked node38 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(11,22),(43,49),(28,28)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node33 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,24),(11,16),(50,56),(28,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece24 : checked node33 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(25,27),(11,16),(50,56),(28,28)] := by decide

private theorem piece25 : checked node39 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(11,16),(50,56),(28,28)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece26 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(17,22),(50,56),(28,28)] := by decide

private theorem piece27 : checked node40 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(11,22),(50,56),(28,28)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node41 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(21,27),(11,22),(43,56),(28,28)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node42 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,22),(43,56),(28,28)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece30 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(23,33),(43,56),(28,28)] := by decide

private theorem piece31 : checked node43 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,33),(43,56),(28,28)] := splitPiece (transfer piece29 (by decide) (by decide)) (transfer piece30 (by decide) (by decide))

private theorem piece32 : checked node44 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,33),(29,56),(28,28)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node14 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(34,55),(29,56),(28,28)] := by decide

private theorem piece34 : checked node45 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,55),(29,56),(28,28)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node46 4 (some (1,![(19,21),(21,55),(1,56),(0,56)])) ![(13,27),(11,55),(1,56),(28,28)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

private theorem piece36 : checked node47 5 none ![(20,20),(25,51),(1,56),(0,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece4 (by decide) (by decide)
  · exact transfer piece35 (by decide) (by decide)

private theorem piece37 : checked node48 5 (some (0,![(3,41),(31,45),(1,56),(0,43)])) ![(20,20),(25,51),(1,56),(0,53)] := endPiece (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node50 5 (some (0,![(3,41),(31,45),(1,56),(0,43)])) ![(1,45),(25,51),(20,20),(0,53)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node14 5 (some (0,![(3,41),(31,45),(1,56),(0,43)])) ![(1,45),(25,51),(1,56),(20,20)] := by decide

private theorem piece40 : checked node51 6 none ![(7,37),(38,38),(1,56),(0,33)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece37 (by decide) (by decide)
  · trivial
  · exact transfer piece38 (by decide) (by decide)
  · exact transfer piece39 (by decide) (by decide)

private theorem piece41 : checked node52 6 (some (0,![(11,33),(0,55),(1,56),(5,23)])) ![(7,37),(38,38),(1,56),(0,33)] := endPiece (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node1 6 (some (0,![(11,33),(0,55),(1,56),(5,23)])) ![(7,37),(0,55),(38,38),(0,33)] := by decide

private theorem piece43 : checked node53 7 none ![(15,29),(0,55),(1,56),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece41 (by decide) (by decide)
  · exact transfer piece42 (by decide) (by decide)
  · trivial

private theorem piece44 : checked node54 7 (some (0,![(19,25),(0,49),(7,56),(0,56)])) ![(15,29),(0,55),(1,56),(14,14)] := endPiece (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node55 8 none ![(22,22),(0,41),(15,56),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece44 (by decide) (by decide)

private theorem piece46 : checked node56 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(22,22),(0,41),(15,56),(0,47)] := endPiece (transfer piece45 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece47 : checked node67 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(22,22),(15,56),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece48 : checked node0 7 none ![(36,36),(0,55),(9,35),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece49 : checked node72 7 none ![(36,36),(0,13),(9,22),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece50 : checked node89 7 none ![(36,36),(0,6),(23,35),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece51 : checked node89 7 none ![(36,36),(7,13),(23,35),(29,42)] := by decide

private theorem piece52 : checked node90 7 none ![(36,36),(0,13),(23,35),(29,42)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node91 7 none ![(36,36),(0,13),(9,35),(29,42)] := splitPiece (transfer piece49 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node107 7 none ![(36,36),(0,13),(9,35),(43,56)] := by decide

private theorem piece55 : checked node108 7 none ![(36,36),(0,13),(9,35),(29,56)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece56 : checked node7 7 none ![(36,36),(14,27),(9,35),(29,56)] := by decide

private theorem piece57 : checked node109 7 none ![(36,36),(0,27),(9,35),(29,56)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node7 7 none ![(36,36),(28,55),(9,35),(29,56)] := by decide

private theorem piece59 : checked node110 7 none ![(36,36),(0,55),(9,35),(29,56)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node111 7 none ![(36,36),(0,55),(9,35),(0,56)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

private theorem piece61 : checked node112 7 (some (0,![(1,39),(0,49),(15,29),(0,56)])) ![(36,36),(0,55),(9,35),(0,56)] := endPiece (transfer piece60 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece62 : checked node114 7 (some (0,![(1,39),(0,49),(15,29),(0,56)])) ![(1,43),(36,36),(9,35),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node1 7 (some (0,![(1,39),(0,49),(15,29),(0,56)])) ![(1,43),(0,55),(9,35),(36,36)] := by decide

private theorem piece64 : checked node115 8 none ![(1,35),(0,41),(22,22),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece61 (by decide) (by decide)
  · exact transfer piece62 (by decide) (by decide)
  · trivial
  · exact transfer piece63 (by decide) (by decide)

private theorem piece65 : checked node116 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(0,41),(22,22),(0,47)] := endPiece (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node117 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(0,20),(15,35),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece67 : checked node122 5 none ![(24,24),(0,13),(15,25),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece68 : checked node138 5 none ![(24,24),(0,6),(26,35),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece69 : checked node138 5 none ![(24,24),(7,13),(26,35),(37,46)] := by decide

private theorem piece70 : checked node139 5 none ![(24,24),(0,13),(26,35),(37,46)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece71 : checked node140 5 none ![(24,24),(0,13),(26,35),(47,56)] := by decide

private theorem piece72 : checked node141 5 none ![(24,24),(0,13),(26,35),(37,56)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node142 5 none ![(24,24),(0,13),(15,35),(37,56)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece74 : checked node7 5 none ![(24,24),(14,27),(15,35),(37,56)] := by decide

private theorem piece75 : checked node143 5 none ![(24,24),(0,27),(15,35),(37,56)] := splitPiece (transfer piece73 (by decide) (by decide)) (transfer piece74 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece76 : checked node146 5 none ![(24,24),(0,27),(36,56),(37,56)] := by decide

private theorem piece77 : checked node147 5 none ![(24,24),(0,27),(15,56),(37,56)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece78 : checked node7 5 none ![(24,24),(28,55),(15,56),(37,56)] := by decide

private theorem piece79 : checked node148 5 none ![(24,24),(0,55),(15,56),(37,56)] := splitPiece (transfer piece77 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

private theorem piece80 : checked node149 5 (some (0,![(1,37),(0,55),(21,56),(47,56)])) ![(24,24),(0,55),(15,56),(37,56)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece81 : checked node14 5 (some (0,![(1,37),(0,55),(21,56),(47,56)])) ![(1,41),(24,24),(15,56),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece82 : checked node0 4 none ![(22,22),(0,27),(11,37),(17,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece83 : checked node122 4 none ![(22,22),(0,13),(11,24),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece84 : checked node126 4 none ![(22,22),(0,6),(25,31),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece85 : checked node165 3 (some (1,![(21,23),(0,9),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(17,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece86 : checked node14 3 (some (1,![(21,23),(0,9),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(37,56)] := by decide

private theorem piece87 : checked node166 3 (some (1,![(21,23),(0,9),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(17,56)] := splitPiece (transfer piece85 (by decide) (by decide)) (transfer piece86 (by decide) (by decide))

private theorem piece88 : checked node167 4 none ![(22,22),(0,6),(32,37),(37,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece87 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece89 : checked node168 4 none ![(22,22),(0,6),(25,37),(37,46)] := splitPiece (transfer piece84 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece90 : checked node126 4 none ![(22,22),(7,13),(25,31),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node165 3 (some (1,![(21,23),(3,17),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(17,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece92 : checked node14 3 (some (1,![(21,23),(3,17),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(37,56)] := by decide

private theorem piece93 : checked node166 3 (some (1,![(21,23),(3,17),(29,41),(31,51)])) ![(15,29),(14,14),(19,51),(17,56)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

private theorem piece94 : checked node167 4 none ![(22,22),(7,13),(32,37),(37,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece93 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece95 : checked node168 4 none ![(22,22),(7,13),(25,37),(37,46)] := splitPiece (transfer piece90 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node169 4 none ![(22,22),(0,13),(25,37),(37,46)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece95 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece97 : checked node140 4 none ![(22,22),(0,13),(25,37),(47,56)] := by decide

private theorem piece98 : checked node170 4 none ![(22,22),(0,13),(25,37),(37,56)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node171 4 none ![(22,22),(0,13),(11,37),(37,56)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece100 : checked node7 4 none ![(22,22),(14,27),(11,37),(37,56)] := by decide

private theorem piece101 : checked node172 4 none ![(22,22),(0,27),(11,37),(37,56)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node173 4 none ![(22,22),(0,27),(11,37),(17,56)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece101 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece103 : checked node118 4 none ![(22,22),(28,55),(11,37),(17,56)] := by decide

private theorem piece104 : checked node174 4 none ![(22,22),(0,55),(11,37),(17,56)] := splitPiece (transfer piece102 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

private theorem piece105 : checked node175 4 (some (0,![(1,45),(0,55),(17,31),(27,56)])) ![(22,22),(0,55),(11,37),(17,56)] := endPiece (transfer piece104 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece106 : checked node177 4 (some (0,![(1,45),(0,55),(17,31),(27,56)])) ![(1,49),(22,22),(11,37),(17,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node0 3 none ![(36,36),(0,55),(9,35),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece108 : checked node72 3 none ![(36,36),(0,13),(9,22),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece109 : checked node89 3 none ![(36,36),(0,6),(23,35),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece110 : checked node89 3 none ![(36,36),(7,13),(23,35),(29,42)] := by decide

private theorem piece111 : checked node90 3 none ![(36,36),(0,13),(23,35),(29,42)] := splitPiece (transfer piece109 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node91 3 none ![(36,36),(0,13),(9,35),(29,42)] := splitPiece (transfer piece108 (by decide) (by decide)) (transfer piece111 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece113 : checked node107 3 none ![(36,36),(0,13),(9,35),(43,56)] := by decide

private theorem piece114 : checked node108 3 none ![(36,36),(0,13),(9,35),(29,56)] := splitPiece (transfer piece112 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node7 3 none ![(36,36),(14,27),(9,35),(29,56)] := by decide

private theorem piece116 : checked node109 3 none ![(36,36),(0,27),(9,35),(29,56)] := splitPiece (transfer piece114 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece117 : checked node7 3 none ![(36,36),(28,55),(9,35),(29,56)] := by decide

private theorem piece118 : checked node110 3 none ![(36,36),(0,55),(9,35),(29,56)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node111 3 none ![(36,36),(0,55),(9,35),(0,56)] := splitPiece (transfer piece107 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node112 3 (some (0,![(1,53),(0,55),(15,29),(7,56)])) ![(36,36),(0,55),(9,35),(0,56)] := endPiece (transfer piece119 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece121 : checked node13 3 (some (0,![(1,53),(0,55),(15,29),(7,56)])) ![(1,55),(36,36),(9,35),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece122 : checked node1 3 (some (0,![(1,53),(0,55),(15,29),(7,56)])) ![(1,55),(0,55),(9,35),(36,36)] := by decide

private theorem piece123 : checked node178 4 none ![(1,49),(0,55),(22,22),(17,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece120 (by decide) (by decide)
  · exact transfer piece121 (by decide) (by decide)
  · trivial
  · exact transfer piece122 (by decide) (by decide)

private theorem piece124 : checked node179 4 (some (0,![(1,45),(0,55),(17,31),(27,56)])) ![(1,49),(0,55),(22,22),(17,56)] := endPiece (transfer piece123 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece125 : checked node1 4 (some (0,![(1,45),(0,55),(17,31),(27,56)])) ![(1,49),(0,55),(11,37),(22,22)] := by decide

private theorem piece126 : checked node180 5 none ![(1,41),(0,55),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece105 (by decide) (by decide)
  · exact transfer piece106 (by decide) (by decide)
  · exact transfer piece124 (by decide) (by decide)
  · exact transfer piece125 (by decide) (by decide)

private theorem piece127 : checked node181 5 (some (0,![(1,37),(0,55),(21,56),(47,56)])) ![(1,41),(0,55),(24,24),(37,56)] := endPiece (transfer piece126 (by decide) (by decide))

private theorem piece128 : checked node182 6 none ![(1,33),(0,47),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece80 (by decide) (by decide)
  · exact transfer piece81 (by decide) (by decide)
  · exact transfer piece127 (by decide) (by decide)
  · trivial

private theorem piece129 : checked node183 6 (some (0,![(1,29),(0,41),(35,49),(0,51)])) ![(1,33),(0,47),(29,55),(56,56)] := endPiece (transfer piece128 (by decide) (by decide))

private theorem piece130 : checked node184 7 none ![(1,25),(0,33),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece129 (by decide) (by decide)

private theorem piece131 : checked node185 7 (some (0,![(1,21),(0,27),(29,56),(13,31)])) ![(1,25),(0,33),(42,42),(3,41)] := endPiece (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node186 8 none ![(1,18),(0,20),(36,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece131 (by decide) (by decide)
  · trivial

private theorem piece133 : checked node187 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,18),(0,20),(36,56),(22,22)] := endPiece (transfer piece132 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece134 : checked node122 5 none ![(24,24),(0,12),(15,25),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece135 : checked node138 5 none ![(24,24),(7,12),(26,35),(37,46)] := by decide

private theorem piece136 : checked node139 5 none ![(24,24),(0,12),(26,35),(37,46)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece135 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece137 : checked node140 5 none ![(24,24),(0,12),(26,35),(47,56)] := by decide

private theorem piece138 : checked node141 5 none ![(24,24),(0,12),(26,35),(37,56)] := splitPiece (transfer piece136 (by decide) (by decide)) (transfer piece137 (by decide) (by decide))

private theorem piece139 : checked node142 5 none ![(24,24),(0,12),(15,35),(37,56)] := splitPiece (transfer piece134 (by decide) (by decide)) (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece140 : checked node192 5 none ![(24,24),(13,25),(15,25),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node195 5 none ![(24,24),(13,25),(26,35),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node198 5 none ![(24,24),(13,25),(26,35),(47,56)] := by decide

private theorem piece143 : checked node199 5 none ![(24,24),(13,25),(26,35),(37,56)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece142 (by decide) (by decide))

private theorem piece144 : checked node200 5 none ![(24,24),(13,25),(15,35),(37,56)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

private theorem piece145 : checked node201 5 none ![(24,24),(0,25),(15,35),(37,56)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece144 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece146 : checked node146 5 none ![(24,24),(0,25),(36,56),(37,56)] := by decide

private theorem piece147 : checked node202 5 none ![(24,24),(0,25),(15,56),(37,56)] := splitPiece (transfer piece145 (by decide) (by decide)) (transfer piece146 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece148 : checked node7 5 none ![(24,24),(26,51),(15,56),(37,56)] := by decide

private theorem piece149 : checked node203 5 none ![(24,24),(0,51),(15,56),(37,56)] := splitPiece (transfer piece147 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

private theorem piece150 : checked node204 5 (some (0,![(1,47),(0,45),(21,56),(47,56)])) ![(24,24),(0,51),(15,56),(37,56)] := endPiece (transfer piece149 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece151 : checked node14 5 (some (0,![(1,47),(0,45),(21,56),(47,56)])) ![(1,51),(24,24),(15,56),(37,56)] := by decide

private theorem piece152 : checked node175 4 (some (0,![(1,55),(0,55),(17,31),(27,56)])) ![(22,22),(0,55),(11,37),(17,56)] := endPiece (transfer piece104 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece153 : checked node206 4 (some (0,![(1,55),(0,55),(17,31),(27,56)])) ![(1,55),(22,22),(11,37),(17,56)] := by decide

private theorem piece154 : checked node112 3 (some (0,![(1,55),(0,55),(15,29),(7,56)])) ![(36,36),(0,55),(9,35),(0,56)] := endPiece (transfer piece119 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece155 : checked node13 3 (some (0,![(1,55),(0,55),(15,29),(7,56)])) ![(1,55),(36,36),(9,35),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece156 : checked node1 3 (some (0,![(1,55),(0,55),(15,29),(7,56)])) ![(1,55),(0,55),(9,35),(36,36)] := by decide

private theorem piece157 : checked node178 4 none ![(1,55),(0,55),(22,22),(17,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece154 (by decide) (by decide)
  · exact transfer piece155 (by decide) (by decide)
  · trivial
  · exact transfer piece156 (by decide) (by decide)

private theorem piece158 : checked node179 4 (some (0,![(1,55),(0,55),(17,31),(27,56)])) ![(1,55),(0,55),(22,22),(17,56)] := endPiece (transfer piece157 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece159 : checked node1 4 (some (0,![(1,55),(0,55),(17,31),(27,56)])) ![(1,55),(0,55),(11,37),(22,22)] := by decide

private theorem piece160 : checked node207 5 none ![(1,51),(0,51),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)

private theorem piece161 : checked node208 5 (some (0,![(1,47),(0,45),(21,56),(47,56)])) ![(1,51),(0,51),(24,24),(37,56)] := endPiece (transfer piece160 (by decide) (by decide))

private theorem piece162 : checked node209 6 none ![(3,43),(0,37),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece150 (by decide) (by decide)
  · exact transfer piece151 (by decide) (by decide)
  · exact transfer piece161 (by decide) (by decide)
  · trivial

private theorem piece163 : checked node210 6 (some (0,![(7,39),(0,31),(35,49),(0,51)])) ![(3,43),(0,37),(29,55),(56,56)] := endPiece (transfer piece162 (by decide) (by decide))

private theorem piece164 : checked node211 7 none ![(11,35),(0,23),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece163 (by decide) (by decide)

private theorem piece165 : checked node212 7 (some (0,![(15,31),(0,17),(29,53),(13,31)])) ![(11,35),(0,23),(42,42),(3,41)] := endPiece (transfer piece164 (by decide) (by decide))

private theorem piece166 : checked node213 8 none ![(19,27),(0,10),(36,46),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece165 (by decide) (by decide)
  · trivial

private theorem piece167 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,27),(0,10),(36,46),(22,22)] := endPiece (transfer piece166 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece168 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(36,41),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece169 : checked node122 5 none ![(24,24),(0,11),(15,25),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece170 : checked node138 5 none ![(24,24),(0,5),(26,35),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece171 : checked node138 5 none ![(24,24),(6,11),(26,35),(37,46)] := by decide

private theorem piece172 : checked node215 5 none ![(24,24),(0,11),(26,35),(37,46)] := splitPiece (transfer piece170 (by decide) (by decide)) (transfer piece171 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece173 : checked node140 5 none ![(24,24),(0,11),(26,35),(47,56)] := by decide

private theorem piece174 : checked node216 5 none ![(24,24),(0,11),(26,35),(37,56)] := splitPiece (transfer piece172 (by decide) (by decide)) (transfer piece173 (by decide) (by decide))

private theorem piece175 : checked node217 5 none ![(24,24),(0,11),(15,35),(37,56)] := splitPiece (transfer piece169 (by decide) (by decide)) (transfer piece174 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece176 : checked node192 5 none ![(24,24),(12,23),(15,25),(37,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece177 : checked node218 5 none ![(24,24),(12,23),(26,35),(37,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece178 : checked node198 5 none ![(24,24),(12,23),(26,35),(47,56)] := by decide

private theorem piece179 : checked node219 5 none ![(24,24),(12,23),(26,35),(37,56)] := splitPiece (transfer piece177 (by decide) (by decide)) (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node220 5 none ![(24,24),(12,23),(15,35),(37,56)] := splitPiece (transfer piece176 (by decide) (by decide)) (transfer piece179 (by decide) (by decide))

private theorem piece181 : checked node221 5 none ![(24,24),(0,23),(15,35),(37,56)] := splitPiece (transfer piece175 (by decide) (by decide)) (transfer piece180 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece182 : checked node146 5 none ![(24,24),(0,23),(36,56),(37,56)] := by decide

private theorem piece183 : checked node222 5 none ![(24,24),(0,23),(15,56),(37,56)] := splitPiece (transfer piece181 (by decide) (by decide)) (transfer piece182 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece184 : checked node7 5 none ![(24,24),(24,47),(15,56),(37,56)] := by decide

private theorem piece185 : checked node223 5 none ![(24,24),(0,47),(15,56),(37,56)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece184 (by decide) (by decide))

private theorem piece186 : checked node224 5 (some (0,![(9,51),(0,41),(21,56),(47,56)])) ![(24,24),(0,47),(15,56),(37,56)] := endPiece (transfer piece185 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece187 : checked node14 5 (some (0,![(9,51),(0,41),(21,56),(47,56)])) ![(5,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece188 : checked node207 5 none ![(5,55),(0,47),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)

private theorem piece189 : checked node208 5 (some (0,![(9,51),(0,41),(21,56),(47,56)])) ![(5,55),(0,47),(24,24),(37,56)] := endPiece (transfer piece188 (by decide) (by decide))

private theorem piece190 : checked node225 6 none ![(13,47),(0,33),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece186 (by decide) (by decide)
  · exact transfer piece187 (by decide) (by decide)
  · exact transfer piece189 (by decide) (by decide)
  · trivial

private theorem piece191 : checked node226 6 (some (0,![(17,43),(0,27),(35,49),(0,51)])) ![(13,47),(0,33),(29,55),(56,56)] := endPiece (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node227 7 none ![(21,39),(0,19),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece191 (by decide) (by decide)

private theorem piece193 : checked node228 7 (some (0,![(25,35),(0,13),(35,53),(13,31)])) ![(21,39),(0,19),(42,42),(3,41)] := endPiece (transfer piece192 (by decide) (by decide))

private theorem piece194 : checked node229 8 none ![(28,31),(0,5),(42,46),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece193 (by decide) (by decide)
  · trivial

private theorem piece195 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(0,5),(42,46),(22,22)] := endPiece (transfer piece194 (by decide) (by decide))

private theorem piece196 : checked node204 5 (some (0,![(11,53),(0,45),(21,56),(47,56)])) ![(24,24),(0,51),(15,56),(37,56)] := endPiece (transfer piece149 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece197 : checked node14 5 (some (0,![(11,53),(0,45),(21,56),(47,56)])) ![(7,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece198 : checked node175 4 (some (0,![(3,55),(0,55),(17,31),(27,56)])) ![(22,22),(0,55),(11,37),(17,56)] := endPiece (transfer piece104 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece199 : checked node206 4 (some (0,![(3,55),(0,55),(17,31),(27,56)])) ![(1,55),(22,22),(11,37),(17,56)] := by decide

private theorem piece200 : checked node179 4 (some (0,![(3,55),(0,55),(17,31),(27,56)])) ![(1,55),(0,55),(22,22),(17,56)] := endPiece (transfer piece157 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece201 : checked node1 4 (some (0,![(3,55),(0,55),(17,31),(27,56)])) ![(1,55),(0,55),(11,37),(22,22)] := by decide

private theorem piece202 : checked node207 5 none ![(7,55),(0,51),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece198 (by decide) (by decide)
  · exact transfer piece199 (by decide) (by decide)
  · exact transfer piece200 (by decide) (by decide)
  · exact transfer piece201 (by decide) (by decide)

private theorem piece203 : checked node208 5 (some (0,![(11,53),(0,45),(21,56),(47,56)])) ![(7,55),(0,51),(24,24),(37,56)] := endPiece (transfer piece202 (by decide) (by decide))

private theorem piece204 : checked node209 6 none ![(15,49),(0,37),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece196 (by decide) (by decide)
  · exact transfer piece197 (by decide) (by decide)
  · exact transfer piece203 (by decide) (by decide)
  · trivial

private theorem piece205 : checked node210 6 (some (0,![(19,45),(0,31),(35,49),(0,56)])) ![(15,49),(0,37),(29,55),(56,56)] := endPiece (transfer piece204 (by decide) (by decide))

private theorem piece206 : checked node211 7 none ![(23,41),(0,23),(42,42),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece205 (by decide) (by decide)

private theorem piece207 : checked node212 7 (some (0,![(27,37),(0,17),(31,56),(7,37)])) ![(23,41),(0,23),(42,42),(0,47)] := endPiece (transfer piece206 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece208 : checked node236 7 (some (0,![(27,37),(0,17),(31,56),(7,37)])) ![(23,41),(0,23),(25,56),(42,42)] := by decide

private theorem piece209 : checked node237 8 none ![(31,33),(0,9),(39,49),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece207 (by decide) (by decide)
  · exact transfer piece208 (by decide) (by decide)

private theorem piece210 : checked node238 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(0,5),(42,46),(22,22)] := midPiece (transfer piece209 (by decide) (by decide))

private theorem piece211 : checked node239 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(42,46),(22,22)] := splitPiece (transfer piece195 (by decide) (by decide)) (transfer piece210 (by decide) (by decide))

private theorem piece212 : checked node240 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(36,46),(22,22)] := splitPiece (transfer piece168 (by decide) (by decide)) (transfer piece211 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece213 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(36,41),(22,22)] := by decide

private theorem piece214 : checked node204 5 (some (0,![(9,51),(0,45),(21,56),(47,56)])) ![(24,24),(0,51),(15,56),(37,56)] := endPiece (transfer piece149 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece215 : checked node14 5 (some (0,![(9,51),(0,45),(21,56),(47,56)])) ![(5,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece216 : checked node207 5 none ![(5,55),(0,51),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)

private theorem piece217 : checked node208 5 (some (0,![(9,51),(0,45),(21,56),(47,56)])) ![(5,55),(0,51),(24,24),(37,56)] := endPiece (transfer piece216 (by decide) (by decide))

private theorem piece218 : checked node209 6 none ![(13,47),(0,37),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece214 (by decide) (by decide)
  · exact transfer piece215 (by decide) (by decide)
  · exact transfer piece217 (by decide) (by decide)
  · trivial

private theorem piece219 : checked node210 6 (some (0,![(17,43),(0,31),(35,49),(0,51)])) ![(13,47),(0,37),(29,55),(56,56)] := endPiece (transfer piece218 (by decide) (by decide))

private theorem piece220 : checked node211 7 none ![(21,39),(0,23),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece219 (by decide) (by decide)

private theorem piece221 : checked node212 7 (some (0,![(25,35),(0,17),(35,53),(13,31)])) ![(21,39),(0,23),(42,42),(3,41)] := endPiece (transfer piece220 (by decide) (by decide))

private theorem piece222 : checked node213 8 none ![(28,31),(6,10),(42,46),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece221 (by decide) (by decide)
  · trivial

private theorem piece223 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(6,10),(42,46),(22,22)] := endPiece (transfer piece222 (by decide) (by decide))

private theorem piece224 : checked node149 5 (some (0,![(11,53),(0,49),(21,56),(47,56)])) ![(24,24),(0,55),(15,56),(37,56)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece225 : checked node14 5 (some (0,![(11,53),(0,49),(21,56),(47,56)])) ![(7,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece226 : checked node207 5 none ![(7,55),(0,55),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece198 (by decide) (by decide)
  · exact transfer piece199 (by decide) (by decide)
  · exact transfer piece200 (by decide) (by decide)
  · exact transfer piece201 (by decide) (by decide)

private theorem piece227 : checked node208 5 (some (0,![(11,53),(0,49),(21,56),(47,56)])) ![(7,55),(0,55),(24,24),(37,56)] := endPiece (transfer piece226 (by decide) (by decide))

private theorem piece228 : checked node241 6 none ![(15,49),(0,41),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece224 (by decide) (by decide)
  · exact transfer piece225 (by decide) (by decide)
  · exact transfer piece227 (by decide) (by decide)
  · trivial

private theorem piece229 : checked node242 6 (some (0,![(19,45),(0,35),(35,49),(0,56)])) ![(15,49),(0,41),(29,55),(56,56)] := endPiece (transfer piece228 (by decide) (by decide))

private theorem piece230 : checked node243 7 none ![(23,41),(0,27),(42,42),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece229 (by decide) (by decide)

private theorem piece231 : checked node244 7 (some (0,![(27,37),(0,21),(31,56),(7,37)])) ![(23,41),(0,27),(42,42),(0,47)] := endPiece (transfer piece230 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece232 : checked node236 7 (some (0,![(27,37),(0,21),(31,56),(7,37)])) ![(23,41),(0,27),(25,56),(42,42)] := by decide

private theorem piece233 : checked node245 8 none ![(31,33),(3,13),(39,49),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece231 (by decide) (by decide)
  · exact transfer piece232 (by decide) (by decide)

private theorem piece234 : checked node246 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(6,10),(42,46),(22,22)] := midPiece (transfer piece233 (by decide) (by decide))

private theorem piece235 : checked node247 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(42,46),(22,22)] := splitPiece (transfer piece223 (by decide) (by decide)) (transfer piece234 (by decide) (by decide))

private theorem piece236 : checked node248 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(36,46),(22,22)] := splitPiece (transfer piece213 (by decide) (by decide)) (transfer piece235 (by decide) (by decide))

private theorem piece237 : checked node249 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,10),(36,46),(22,22)] := splitPiece (transfer piece212 (by decide) (by decide)) (transfer piece236 (by decide) (by decide))

private theorem piece238 : checked node250 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(0,10),(36,46),(22,22)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

private theorem piece239 : checked node212 7 (some (0,![(15,31),(0,17),(39,56),(13,31)])) ![(11,35),(0,23),(42,42),(3,41)] := endPiece (transfer piece164 (by decide) (by decide))

private theorem piece240 : checked node213 8 none ![(19,27),(0,10),(47,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece239 (by decide) (by decide)
  · trivial

private theorem piece241 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,27),(0,10),(47,56),(22,22)] := endPiece (transfer piece240 (by decide) (by decide))

private theorem piece242 : checked node228 7 (some (0,![(25,35),(0,13),(39,56),(13,31)])) ![(21,39),(0,19),(42,42),(3,41)] := endPiece (transfer piece192 (by decide) (by decide))

private theorem piece243 : checked node229 8 none ![(28,31),(0,5),(47,51),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece242 (by decide) (by decide)
  · trivial

private theorem piece244 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(0,5),(47,51),(22,22)] := endPiece (transfer piece243 (by decide) (by decide))

private theorem piece245 : checked node212 7 (some (0,![(27,37),(0,17),(35,56),(7,37)])) ![(23,41),(0,23),(42,42),(0,47)] := endPiece (transfer piece206 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece246 : checked node251 7 (some (0,![(27,37),(0,17),(35,56),(7,37)])) ![(23,41),(0,23),(29,56),(42,42)] := by decide

private theorem piece247 : checked node252 8 none ![(31,33),(0,9),(43,55),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece245 (by decide) (by decide)
  · exact transfer piece246 (by decide) (by decide)

private theorem piece248 : checked node253 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(0,5),(47,51),(22,22)] := midPiece (transfer piece247 (by decide) (by decide))

private theorem piece249 : checked node254 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(47,51),(22,22)] := splitPiece (transfer piece244 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

private theorem piece250 : checked node228 7 (some (0,![(25,35),(0,13),(45,56),(13,31)])) ![(21,39),(0,19),(42,42),(3,41)] := endPiece (transfer piece192 (by decide) (by decide))

private theorem piece251 : checked node229 8 none ![(28,31),(0,5),(52,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece250 (by decide) (by decide)
  · trivial

private theorem piece252 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(0,5),(52,56),(22,22)] := endPiece (transfer piece251 (by decide) (by decide))

private theorem piece253 : checked node212 7 (some (0,![(27,37),(0,17),(41,56),(7,37)])) ![(23,41),(0,23),(42,42),(0,47)] := endPiece (transfer piece206 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece254 : checked node251 7 (some (0,![(27,37),(0,17),(41,56),(7,37)])) ![(23,41),(0,23),(35,56),(42,42)] := by decide

private theorem piece255 : checked node252 8 none ![(31,33),(0,9),(49,56),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece253 (by decide) (by decide)
  · exact transfer piece254 (by decide) (by decide)

private theorem piece256 : checked node253 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(0,5),(52,56),(22,22)] := midPiece (transfer piece255 (by decide) (by decide))

private theorem piece257 : checked node254 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(52,56),(22,22)] := splitPiece (transfer piece252 (by decide) (by decide)) (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node255 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,5),(47,56),(22,22)] := splitPiece (transfer piece249 (by decide) (by decide)) (transfer piece257 (by decide) (by decide))

private theorem piece259 : checked node212 7 (some (0,![(25,35),(0,17),(39,56),(13,31)])) ![(21,39),(0,23),(42,42),(3,41)] := endPiece (transfer piece220 (by decide) (by decide))

private theorem piece260 : checked node213 8 none ![(28,31),(6,10),(47,51),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece259 (by decide) (by decide)
  · trivial

private theorem piece261 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(6,10),(47,51),(22,22)] := endPiece (transfer piece260 (by decide) (by decide))

private theorem piece262 : checked node244 7 (some (0,![(27,37),(0,21),(35,56),(7,37)])) ![(23,41),(0,27),(42,42),(0,47)] := endPiece (transfer piece230 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece263 : checked node251 7 (some (0,![(27,37),(0,21),(35,56),(7,37)])) ![(23,41),(0,27),(29,56),(42,42)] := by decide

private theorem piece264 : checked node256 8 none ![(31,33),(3,13),(43,55),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece262 (by decide) (by decide)
  · exact transfer piece263 (by decide) (by decide)

private theorem piece265 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(6,10),(47,51),(22,22)] := midPiece (transfer piece264 (by decide) (by decide))

private theorem piece266 : checked node258 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(47,51),(22,22)] := splitPiece (transfer piece261 (by decide) (by decide)) (transfer piece265 (by decide) (by decide))

private theorem piece267 : checked node212 7 (some (0,![(25,35),(0,17),(45,56),(13,31)])) ![(21,39),(0,23),(42,42),(3,41)] := endPiece (transfer piece220 (by decide) (by decide))

private theorem piece268 : checked node213 8 none ![(28,31),(6,10),(52,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece267 (by decide) (by decide)
  · trivial

private theorem piece269 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(6,10),(52,56),(22,22)] := endPiece (transfer piece268 (by decide) (by decide))

private theorem piece270 : checked node244 7 (some (0,![(27,37),(0,21),(41,56),(7,37)])) ![(23,41),(0,27),(42,42),(0,47)] := endPiece (transfer piece230 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece271 : checked node251 7 (some (0,![(27,37),(0,21),(41,56),(7,37)])) ![(23,41),(0,27),(35,56),(42,42)] := by decide

private theorem piece272 : checked node256 8 none ![(31,33),(3,13),(49,56),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece270 (by decide) (by decide)
  · exact transfer piece271 (by decide) (by decide)

private theorem piece273 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(6,10),(52,56),(22,22)] := midPiece (transfer piece272 (by decide) (by decide))

private theorem piece274 : checked node258 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(52,56),(22,22)] := splitPiece (transfer piece269 (by decide) (by decide)) (transfer piece273 (by decide) (by decide))

private theorem piece275 : checked node259 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(6,10),(47,56),(22,22)] := splitPiece (transfer piece266 (by decide) (by decide)) (transfer piece274 (by decide) (by decide))

private theorem piece276 : checked node260 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(0,10),(47,56),(22,22)] := splitPiece (transfer piece258 (by decide) (by decide)) (transfer piece275 (by decide) (by decide))

private theorem piece277 : checked node261 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(0,10),(47,56),(22,22)] := splitPiece (transfer piece241 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node262 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(0,10),(36,56),(22,22)] := splitPiece (transfer piece238 (by decide) (by decide)) (transfer piece277 (by decide) (by decide))

private theorem piece279 : checked node149 5 (some (0,![(1,47),(0,55),(21,56),(47,56)])) ![(24,24),(0,55),(15,56),(37,56)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece280 : checked node14 5 (some (0,![(1,47),(0,55),(21,56),(47,56)])) ![(1,51),(24,24),(15,56),(37,56)] := by decide

private theorem piece281 : checked node207 5 none ![(1,51),(0,55),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)

private theorem piece282 : checked node208 5 (some (0,![(1,47),(0,55),(21,56),(47,56)])) ![(1,51),(0,55),(24,24),(37,56)] := endPiece (transfer piece281 (by decide) (by decide))

private theorem piece283 : checked node241 6 none ![(3,43),(0,47),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece279 (by decide) (by decide)
  · exact transfer piece280 (by decide) (by decide)
  · exact transfer piece282 (by decide) (by decide)
  · trivial

private theorem piece284 : checked node242 6 (some (0,![(7,39),(0,41),(35,49),(0,51)])) ![(3,43),(0,47),(29,55),(56,56)] := endPiece (transfer piece283 (by decide) (by decide))

private theorem piece285 : checked node243 7 none ![(11,35),(0,33),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece284 (by decide) (by decide)

private theorem piece286 : checked node244 7 (some (0,![(15,31),(3,27),(29,53),(13,31)])) ![(11,35),(0,33),(42,42),(3,41)] := endPiece (transfer piece285 (by decide) (by decide))

private theorem piece287 : checked node263 8 none ![(19,27),(11,20),(36,46),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece286 (by decide) (by decide)
  · trivial

private theorem piece288 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,27),(11,20),(36,46),(22,22)] := endPiece (transfer piece287 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece289 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,20),(36,41),(22,22)] := by decide

private theorem piece290 : checked node149 5 (some (0,![(9,51),(0,51),(21,56),(47,56)])) ![(24,24),(0,55),(15,56),(37,56)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece291 : checked node14 5 (some (0,![(9,51),(0,51),(21,56),(47,56)])) ![(5,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece292 : checked node207 5 none ![(5,55),(0,55),(24,24),(37,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece159 (by decide) (by decide)

private theorem piece293 : checked node208 5 (some (0,![(9,51),(0,51),(21,56),(47,56)])) ![(5,55),(0,55),(24,24),(37,56)] := endPiece (transfer piece292 (by decide) (by decide))

private theorem piece294 : checked node241 6 none ![(13,47),(0,43),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece290 (by decide) (by decide)
  · exact transfer piece291 (by decide) (by decide)
  · exact transfer piece293 (by decide) (by decide)
  · trivial

private theorem piece295 : checked node242 6 (some (0,![(17,43),(0,37),(35,49),(0,51)])) ![(13,47),(0,43),(29,55),(56,56)] := endPiece (transfer piece294 (by decide) (by decide))

private theorem piece296 : checked node243 7 none ![(21,39),(0,29),(42,42),(3,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece295 (by decide) (by decide)

private theorem piece297 : checked node244 7 (some (0,![(25,35),(3,23),(35,53),(13,31)])) ![(21,39),(0,29),(42,42),(3,41)] := endPiece (transfer piece296 (by decide) (by decide))

private theorem piece298 : checked node263 8 none ![(28,31),(11,15),(42,46),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece297 (by decide) (by decide)
  · trivial

private theorem piece299 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(11,15),(42,46),(22,22)] := endPiece (transfer piece298 (by decide) (by decide))

private theorem piece300 : checked node149 5 (some (0,![(11,53),(0,55),(21,56),(47,56)])) ![(24,24),(0,55),(15,56),(37,56)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece301 : checked node14 5 (some (0,![(11,53),(0,55),(21,56),(47,56)])) ![(7,55),(24,24),(15,56),(37,56)] := by decide

private theorem piece302 : checked node208 5 (some (0,![(11,53),(0,55),(21,56),(47,56)])) ![(7,55),(0,55),(24,24),(37,56)] := endPiece (transfer piece226 (by decide) (by decide))

private theorem piece303 : checked node241 6 none ![(15,49),(0,47),(29,55),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece300 (by decide) (by decide)
  · exact transfer piece301 (by decide) (by decide)
  · exact transfer piece302 (by decide) (by decide)
  · trivial

private theorem piece304 : checked node242 6 (some (0,![(19,45),(0,41),(35,49),(0,56)])) ![(15,49),(0,47),(29,55),(56,56)] := endPiece (transfer piece303 (by decide) (by decide))

private theorem piece305 : checked node243 7 none ![(23,41),(0,33),(42,42),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece304 (by decide) (by decide)

private theorem piece306 : checked node244 7 (some (0,![(27,37),(0,27),(31,56),(7,37)])) ![(23,41),(0,33),(42,42),(0,47)] := endPiece (transfer piece305 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece307 : checked node236 7 (some (0,![(27,37),(0,27),(31,56),(7,37)])) ![(23,41),(0,33),(25,56),(42,42)] := by decide

private theorem piece308 : checked node245 8 none ![(31,33),(7,19),(39,49),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece306 (by decide) (by decide)
  · exact transfer piece307 (by decide) (by decide)

private theorem piece309 : checked node246 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(11,15),(42,46),(22,22)] := midPiece (transfer piece308 (by decide) (by decide))

private theorem piece310 : checked node265 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,15),(42,46),(22,22)] := splitPiece (transfer piece299 (by decide) (by decide)) (transfer piece309 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece311 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(16,20),(42,46),(22,22)] := by decide

private theorem piece312 : checked node266 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,20),(42,46),(22,22)] := splitPiece (transfer piece310 (by decide) (by decide)) (transfer piece311 (by decide) (by decide))

private theorem piece313 : checked node267 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,20),(36,46),(22,22)] := splitPiece (transfer piece289 (by decide) (by decide)) (transfer piece312 (by decide) (by decide))

private theorem piece314 : checked node268 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(11,20),(36,46),(22,22)] := splitPiece (transfer piece288 (by decide) (by decide)) (transfer piece313 (by decide) (by decide))

private theorem piece315 : checked node244 7 (some (0,![(15,31),(3,27),(39,56),(13,31)])) ![(11,35),(0,33),(42,42),(3,41)] := endPiece (transfer piece285 (by decide) (by decide))

private theorem piece316 : checked node263 8 none ![(19,27),(11,20),(47,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece315 (by decide) (by decide)
  · trivial

private theorem piece317 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,27),(11,20),(47,56),(22,22)] := endPiece (transfer piece316 (by decide) (by decide))

private theorem piece318 : checked node244 7 (some (0,![(25,35),(3,23),(39,56),(13,31)])) ![(21,39),(0,29),(42,42),(3,41)] := endPiece (transfer piece296 (by decide) (by decide))

private theorem piece319 : checked node263 8 none ![(28,31),(11,15),(47,51),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece318 (by decide) (by decide)
  · trivial

private theorem piece320 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(11,15),(47,51),(22,22)] := endPiece (transfer piece319 (by decide) (by decide))

private theorem piece321 : checked node244 7 (some (0,![(27,37),(0,27),(35,56),(7,37)])) ![(23,41),(0,33),(42,42),(0,47)] := endPiece (transfer piece305 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece322 : checked node251 7 (some (0,![(27,37),(0,27),(35,56),(7,37)])) ![(23,41),(0,33),(29,56),(42,42)] := by decide

private theorem piece323 : checked node256 8 none ![(31,33),(7,19),(43,55),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece321 (by decide) (by decide)
  · exact transfer piece322 (by decide) (by decide)

private theorem piece324 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(11,15),(47,51),(22,22)] := midPiece (transfer piece323 (by decide) (by decide))

private theorem piece325 : checked node269 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,15),(47,51),(22,22)] := splitPiece (transfer piece320 (by decide) (by decide)) (transfer piece324 (by decide) (by decide))

private theorem piece326 : checked node244 7 (some (0,![(25,35),(3,23),(45,56),(13,31)])) ![(21,39),(0,29),(42,42),(3,41)] := endPiece (transfer piece296 (by decide) (by decide))

private theorem piece327 : checked node263 8 none ![(28,31),(11,15),(52,56),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece326 (by decide) (by decide)
  · trivial

private theorem piece328 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,31),(11,15),(52,56),(22,22)] := endPiece (transfer piece327 (by decide) (by decide))

private theorem piece329 : checked node244 7 (some (0,![(27,37),(0,27),(41,56),(7,37)])) ![(23,41),(0,33),(42,42),(0,47)] := endPiece (transfer piece305 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece330 : checked node251 7 (some (0,![(27,37),(0,27),(41,56),(7,37)])) ![(23,41),(0,33),(35,56),(42,42)] := by decide

private theorem piece331 : checked node256 8 none ![(31,33),(7,19),(49,56),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece329 (by decide) (by decide)
  · exact transfer piece330 (by decide) (by decide)

private theorem piece332 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(32,35),(11,15),(52,56),(22,22)] := midPiece (transfer piece331 (by decide) (by decide))

private theorem piece333 : checked node269 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,15),(52,56),(22,22)] := splitPiece (transfer piece328 (by decide) (by decide)) (transfer piece332 (by decide) (by decide))

private theorem piece334 : checked node270 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,15),(47,56),(22,22)] := splitPiece (transfer piece325 (by decide) (by decide)) (transfer piece333 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece335 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(16,20),(47,56),(22,22)] := by decide

private theorem piece336 : checked node271 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(28,35),(11,20),(47,56),(22,22)] := splitPiece (transfer piece334 (by decide) (by decide)) (transfer piece335 (by decide) (by decide))

private theorem piece337 : checked node272 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(11,20),(47,56),(22,22)] := splitPiece (transfer piece317 (by decide) (by decide)) (transfer piece336 (by decide) (by decide))

private theorem piece338 : checked node273 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(11,20),(36,56),(22,22)] := splitPiece (transfer piece314 (by decide) (by decide)) (transfer piece337 (by decide) (by decide))

private theorem piece339 : checked node274 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(19,35),(0,20),(36,56),(22,22)] := splitPiece (transfer piece278 (by decide) (by decide)) (transfer piece338 (by decide) (by decide))

private theorem piece340 : checked node275 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(0,20),(36,56),(22,22)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece339 (by decide) (by decide))

private theorem piece341 : checked node276 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(0,20),(15,56),(22,22)] := splitPiece (transfer piece66 (by decide) (by decide)) (transfer piece340 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece342 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(21,41),(15,56),(22,22)] := by decide

private theorem piece343 : checked node277 8 (some (2,![(1,33),(0,39),(17,56),(0,43)])) ![(1,35),(0,41),(15,56),(22,22)] := splitPiece (transfer piece341 (by decide) (by decide)) (transfer piece342 (by decide) (by decide))

private theorem piece344 : checked node278 9 none ![(1,28),(0,27),(29,56),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece46 (by decide) (by decide)
  · exact transfer piece47 (by decide) (by decide)
  · exact transfer piece65 (by decide) (by decide)
  · exact transfer piece343 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece345 : checked node285 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(34,34),(0,41),(15,56),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece346 : checked node310 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(34,34),(15,56),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece347 : checked node312 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,35),(14,14),(17,34),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece348 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,35),(14,14),(35,51),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece349 : checked node328 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,25),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece350 : checked node332 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,20),(14,14),(44,47),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece351 : checked node336 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,20),(14,14),(48,51),(15,21)] := by decide

private theorem piece352 : checked node337 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,20),(14,14),(44,51),(15,21)] := splitPiece (transfer piece350 (by decide) (by decide)) (transfer piece351 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece353 : checked node346 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(21,25),(14,14),(44,51),(15,21)] := by decide

private theorem piece354 : checked node347 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,25),(14,14),(44,51),(15,21)] := splitPiece (transfer piece352 (by decide) (by decide)) (transfer piece353 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece355 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,25),(14,14),(44,51),(22,28)] := by decide

private theorem piece356 : checked node348 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,25),(14,14),(44,51),(15,28)] := splitPiece (transfer piece354 (by decide) (by decide)) (transfer piece355 (by decide) (by decide))

private theorem piece357 : checked node349 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,25),(14,14),(35,51),(15,28)] := splitPiece (transfer piece349 (by decide) (by decide)) (transfer piece356 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece358 : checked node361 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,35),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece359 : checked node368 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,30),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece360 : checked node375 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(31,35),(14,14),(44,51),(15,21)] := by decide

private theorem piece361 : checked node376 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,35),(14,14),(44,51),(15,21)] := splitPiece (transfer piece359 (by decide) (by decide)) (transfer piece360 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece362 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,35),(14,14),(44,51),(22,28)] := by decide

private theorem piece363 : checked node377 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,35),(14,14),(44,51),(15,28)] := splitPiece (transfer piece361 (by decide) (by decide)) (transfer piece362 (by decide) (by decide))

private theorem piece364 : checked node378 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(26,35),(14,14),(35,51),(15,28)] := splitPiece (transfer piece358 (by decide) (by decide)) (transfer piece363 (by decide) (by decide))

private theorem piece365 : checked node379 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,35),(14,14),(35,51),(15,28)] := splitPiece (transfer piece357 (by decide) (by decide)) (transfer piece364 (by decide) (by decide))

private theorem piece366 : checked node380 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,35),(14,14),(35,51),(0,28)] := splitPiece (transfer piece348 (by decide) (by decide)) (transfer piece365 (by decide) (by decide))

private theorem piece367 : checked node381 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,35),(14,14),(17,51),(0,28)] := splitPiece (transfer piece347 (by decide) (by decide)) (transfer piece366 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece368 : checked node1 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,55),(14,14),(17,34),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece369 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,55),(14,14),(35,51),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece370 : checked node393 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,45),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece371 : checked node400 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,40),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece372 : checked node407 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(41,45),(14,14),(44,51),(15,21)] := by decide

private theorem piece373 : checked node408 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,45),(14,14),(44,51),(15,21)] := splitPiece (transfer piece371 (by decide) (by decide)) (transfer piece372 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece374 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,45),(14,14),(44,51),(22,28)] := by decide

private theorem piece375 : checked node409 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,45),(14,14),(44,51),(15,28)] := splitPiece (transfer piece373 (by decide) (by decide)) (transfer piece374 (by decide) (by decide))

private theorem piece376 : checked node410 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,45),(14,14),(35,51),(15,28)] := splitPiece (transfer piece370 (by decide) (by decide)) (transfer piece375 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece377 : checked node422 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,55),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece378 : checked node429 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,50),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece379 : checked node436 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(51,55),(14,14),(44,51),(15,21)] := by decide

private theorem piece380 : checked node437 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,55),(14,14),(44,51),(15,21)] := splitPiece (transfer piece378 (by decide) (by decide)) (transfer piece379 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece381 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,55),(14,14),(44,51),(22,28)] := by decide

private theorem piece382 : checked node438 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,55),(14,14),(44,51),(15,28)] := splitPiece (transfer piece380 (by decide) (by decide)) (transfer piece381 (by decide) (by decide))

private theorem piece383 : checked node439 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(46,55),(14,14),(35,51),(15,28)] := splitPiece (transfer piece377 (by decide) (by decide)) (transfer piece382 (by decide) (by decide))

private theorem piece384 : checked node440 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,55),(14,14),(35,51),(15,28)] := splitPiece (transfer piece376 (by decide) (by decide)) (transfer piece383 (by decide) (by decide))

private theorem piece385 : checked node441 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,55),(14,14),(35,51),(0,28)] := splitPiece (transfer piece369 (by decide) (by decide)) (transfer piece384 (by decide) (by decide))

private theorem piece386 : checked node442 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(36,55),(14,14),(17,51),(0,28)] := splitPiece (transfer piece368 (by decide) (by decide)) (transfer piece385 (by decide) (by decide))

private theorem piece387 : checked node443 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,55),(14,14),(17,51),(0,28)] := splitPiece (transfer piece367 (by decide) (by decide)) (transfer piece386 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece388 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,55),(14,14),(17,51),(29,56)] := by decide

private theorem piece389 : checked node444 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,55),(14,14),(17,51),(0,56)] := splitPiece (transfer piece387 (by decide) (by decide)) (transfer piece388 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece390 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(0,49)])) ![(15,55),(0,53),(17,51),(14,14)] := by decide

private theorem piece391 : checked node445 8 none ![(23,55),(0,39),(31,37),(0,43)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece389 (by decide) (by decide)
  · trivial
  · exact transfer piece390 (by decide) (by decide)

private theorem piece392 : checked node446 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(0,41),(34,34),(0,47)] := midPiece (transfer piece391 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece393 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(0,20),(15,35),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece394 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(36,41),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece395 : checked node0 5 none ![(32,32),(0,41),(1,28),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece396 : checked node449 5 none ![(32,32),(0,20),(29,56),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece397 : checked node0 5 none ![(32,32),(21,41),(29,42),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece398 : checked node452 5 none ![(32,32),(21,31),(43,56),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece399 : checked node19 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece400 : checked node19 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece401 : checked node19 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece402 : checked node465 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece403 : checked node471 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece404 : checked node472 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece402 (by decide) (by decide)) (transfer piece403 (by decide) (by decide))

private theorem piece405 : checked node473 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece401 (by decide) (by decide)) (transfer piece404 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece406 : checked node19 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece407 : checked node484 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece408 : checked node489 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece409 : checked node490 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece407 (by decide) (by decide)) (transfer piece408 (by decide) (by decide))

private theorem piece410 : checked node491 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece406 (by decide) (by decide)) (transfer piece409 (by decide) (by decide))

private theorem piece411 : checked node492 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece405 (by decide) (by decide)) (transfer piece410 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece412 : checked node14 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece413 : checked node493 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece411 (by decide) (by decide)) (transfer piece412 (by decide) (by decide))

private theorem piece414 : checked node494 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece400 (by decide) (by decide)) (transfer piece413 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece415 : checked node14 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece416 : checked node495 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece414 (by decide) (by decide)) (transfer piece415 (by decide) (by decide))

private theorem piece417 : checked node496 4 (some (1,![(31,33),(17,29),(39,53),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece399 (by decide) (by decide)) (transfer piece416 (by decide) (by decide))

private theorem piece418 : checked node497 5 none ![(32,32),(21,26),(43,49),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece417 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece419 : checked node501 5 none ![(32,32),(27,31),(43,49),(10,19)] := by decide

private theorem piece420 : checked node502 5 none ![(32,32),(21,31),(43,49),(10,19)] := splitPiece (transfer piece418 (by decide) (by decide)) (transfer piece419 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece421 : checked node19 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece422 : checked node19 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece423 : checked node19 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece424 : checked node465 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece425 : checked node471 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece426 : checked node472 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece424 (by decide) (by decide)) (transfer piece425 (by decide) (by decide))

private theorem piece427 : checked node473 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece423 (by decide) (by decide)) (transfer piece426 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece428 : checked node19 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece429 : checked node484 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece430 : checked node489 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece431 : checked node490 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece429 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

private theorem piece432 : checked node491 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece428 (by decide) (by decide)) (transfer piece431 (by decide) (by decide))

private theorem piece433 : checked node492 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece427 (by decide) (by decide)) (transfer piece432 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece434 : checked node14 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece435 : checked node493 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece433 (by decide) (by decide)) (transfer piece434 (by decide) (by decide))

private theorem piece436 : checked node494 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece422 (by decide) (by decide)) (transfer piece435 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece437 : checked node14 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece438 : checked node495 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece436 (by decide) (by decide)) (transfer piece437 (by decide) (by decide))

private theorem piece439 : checked node496 4 (some (1,![(31,33),(17,29),(47,56),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece421 (by decide) (by decide)) (transfer piece438 (by decide) (by decide))

private theorem piece440 : checked node497 5 none ![(32,32),(21,26),(50,56),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece439 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece441 : checked node501 5 none ![(32,32),(27,31),(50,56),(10,19)] := by decide

private theorem piece442 : checked node502 5 none ![(32,32),(21,31),(50,56),(10,19)] := splitPiece (transfer piece440 (by decide) (by decide)) (transfer piece441 (by decide) (by decide))

private theorem piece443 : checked node503 5 none ![(32,32),(21,31),(43,56),(10,19)] := splitPiece (transfer piece420 (by decide) (by decide)) (transfer piece442 (by decide) (by decide))

private theorem piece444 : checked node504 5 none ![(32,32),(21,31),(43,56),(0,19)] := splitPiece (transfer piece398 (by decide) (by decide)) (transfer piece443 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece445 : checked node507 5 none ![(32,32),(32,41),(43,56),(0,19)] := by decide

private theorem piece446 : checked node508 5 none ![(32,32),(21,41),(43,56),(0,19)] := splitPiece (transfer piece444 (by decide) (by decide)) (transfer piece445 (by decide) (by decide))

private theorem piece447 : checked node509 5 none ![(32,32),(21,41),(29,56),(0,19)] := splitPiece (transfer piece397 (by decide) (by decide)) (transfer piece446 (by decide) (by decide))

private theorem piece448 : checked node510 5 none ![(32,32),(0,41),(29,56),(0,19)] := splitPiece (transfer piece396 (by decide) (by decide)) (transfer piece447 (by decide) (by decide))

private theorem piece449 : checked node511 5 none ![(32,32),(0,41),(1,56),(0,19)] := splitPiece (transfer piece395 (by decide) (by decide)) (transfer piece448 (by decide) (by decide))

private theorem piece450 : checked node512 5 (some (0,![(3,45),(0,35),(3,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece451 : checked node505 4 none ![(34,34),(19,45),(1,28),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece452 : checked node0 4 none ![(34,34),(19,45),(29,42),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece453 : checked node452 4 none ![(34,34),(19,32),(43,56),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece454 : checked node1 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,39),(42,42),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece455 : checked node1 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,22),(42,42),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece456 : checked node1 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,34),(5,13),(42,42),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece457 : checked node524 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,34),(5,9),(42,42),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece458 : checked node530 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,34),(10,13),(42,42),(35,39)] := by decide

private theorem piece459 : checked node531 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,34),(5,13),(42,42),(35,39)] := splitPiece (transfer piece457 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

private theorem piece460 : checked node532 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,34),(5,13),(42,42),(30,39)] := splitPiece (transfer piece456 (by decide) (by decide)) (transfer piece459 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece461 : checked node1 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(35,41),(5,13),(42,42),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece462 : checked node543 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(35,41),(5,9),(42,42),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece463 : checked node548 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(35,41),(10,13),(42,42),(35,39)] := by decide

private theorem piece464 : checked node549 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(35,41),(5,13),(42,42),(35,39)] := splitPiece (transfer piece462 (by decide) (by decide)) (transfer piece463 (by decide) (by decide))

private theorem piece465 : checked node550 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(35,41),(5,13),(42,42),(30,39)] := splitPiece (transfer piece461 (by decide) (by decide)) (transfer piece464 (by decide) (by decide))

private theorem piece466 : checked node551 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,13),(42,42),(30,39)] := splitPiece (transfer piece460 (by decide) (by decide)) (transfer piece465 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece467 : checked node14 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(14,22),(42,42),(30,39)] := by decide

private theorem piece468 : checked node552 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,22),(42,42),(30,39)] := splitPiece (transfer piece466 (by decide) (by decide)) (transfer piece467 (by decide) (by decide))

private theorem piece469 : checked node553 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,22),(42,42),(20,39)] := splitPiece (transfer piece455 (by decide) (by decide)) (transfer piece468 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece470 : checked node14 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(23,39),(42,42),(20,39)] := by decide

private theorem piece471 : checked node554 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,39),(42,42),(20,39)] := splitPiece (transfer piece469 (by decide) (by decide)) (transfer piece470 (by decide) (by decide))

private theorem piece472 : checked node555 3 (some (1,![(33,35),(15,29),(39,56),(5,25)])) ![(27,41),(5,39),(42,42),(0,39)] := splitPiece (transfer piece454 (by decide) (by decide)) (transfer piece471 (by decide) (by decide))

private theorem piece473 : checked node556 4 none ![(34,34),(19,25),(43,56),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece472 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece474 : checked node501 4 none ![(34,34),(26,32),(43,56),(10,19)] := by decide

private theorem piece475 : checked node557 4 none ![(34,34),(19,32),(43,56),(10,19)] := splitPiece (transfer piece473 (by decide) (by decide)) (transfer piece474 (by decide) (by decide))

private theorem piece476 : checked node558 4 none ![(34,34),(19,32),(43,56),(0,19)] := splitPiece (transfer piece453 (by decide) (by decide)) (transfer piece475 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece477 : checked node507 4 none ![(34,34),(33,45),(43,56),(0,19)] := by decide

private theorem piece478 : checked node559 4 none ![(34,34),(19,45),(43,56),(0,19)] := splitPiece (transfer piece476 (by decide) (by decide)) (transfer piece477 (by decide) (by decide))

private theorem piece479 : checked node560 4 none ![(34,34),(19,45),(29,56),(0,19)] := splitPiece (transfer piece452 (by decide) (by decide)) (transfer piece478 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece480 : checked node7 4 none ![(34,34),(19,45),(29,56),(20,39)] := by decide

private theorem piece481 : checked node561 4 none ![(34,34),(19,45),(29,56),(0,39)] := splitPiece (transfer piece479 (by decide) (by decide)) (transfer piece480 (by decide) (by decide))

private theorem piece482 : checked node562 4 none ![(34,34),(19,45),(1,56),(0,39)] := splitPiece (transfer piece451 (by decide) (by decide)) (transfer piece481 (by decide) (by decide))

private theorem piece483 : checked node563 4 (some (0,![(1,53),(25,39),(1,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece484 : checked node310 4 (some (0,![(1,53),(25,39),(1,56),(0,29)])) ![(1,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece485 : checked node565 4 (some (0,![(1,53),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece486 : checked node14 4 (some (0,![(1,53),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece487 : checked node566 5 none ![(1,49),(32,32),(1,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece483 (by decide) (by decide)
  · exact transfer piece484 (by decide) (by decide)
  · exact transfer piece485 (by decide) (by decide)
  · exact transfer piece486 (by decide) (by decide)

private theorem piece488 : checked node567 5 (some (0,![(3,45),(0,35),(3,56),(0,9)])) ![(1,49),(32,32),(1,56),(0,19)] := endPiece (transfer piece487 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece489 : checked node1 5 (some (0,![(3,45),(0,35),(3,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece490 : checked node568 6 none ![(7,41),(1,27),(11,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece450 (by decide) (by decide)
  · exact transfer piece488 (by decide) (by decide)
  · exact transfer piece489 (by decide) (by decide)
  · trivial

private theorem piece491 : checked node569 6 (some (0,![(11,37),(7,21),(17,56),(0,56)])) ![(7,41),(1,27),(11,56),(0,0)] := endPiece (transfer piece490 (by decide) (by decide))

private theorem piece492 : checked node570 7 none ![(15,33),(14,14),(25,56),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece491 (by decide) (by decide)

private theorem piece493 : checked node571 7 (some (0,![(19,29),(0,13),(31,56),(19,49)])) ![(15,33),(14,14),(25,56),(9,56)] := endPiece (transfer piece492 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece494 : checked node572 7 (some (0,![(19,29),(0,13),(31,56),(19,49)])) ![(15,33),(0,19),(25,56),(14,14)] := by decide

private theorem piece495 : checked node573 8 none ![(23,25),(0,5),(39,49),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece493 (by decide) (by decide)
  · trivial
  · exact transfer piece494 (by decide) (by decide)

private theorem piece496 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(0,2),(42,46),(34,34)] := midPiece (transfer piece495 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece497 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(0,2),(42,46),(34,34)] := by decide

private theorem piece498 : checked node577 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,2),(42,46),(34,34)] := splitPiece (transfer piece496 (by decide) (by decide)) (transfer piece497 (by decide) (by decide))

private theorem piece499 : checked node571 7 (some (0,![(19,29),(0,17),(31,56),(19,49)])) ![(15,33),(14,14),(25,56),(9,56)] := endPiece (transfer piece492 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece500 : checked node572 7 (some (0,![(19,29),(0,17),(31,56),(19,49)])) ![(15,33),(0,23),(25,56),(14,14)] := by decide

private theorem piece501 : checked node573 8 none ![(23,25),(0,9),(39,49),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece499 (by decide) (by decide)
  · trivial
  · exact transfer piece500 (by decide) (by decide)

private theorem piece502 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(3,5),(42,46),(34,34)] := midPiece (transfer piece501 (by decide) (by decide))

private theorem piece503 : checked node512 5 (some (0,![(5,45),(0,35),(7,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

private theorem piece504 : checked node567 5 (some (0,![(5,45),(0,35),(7,56),(0,9)])) ![(1,49),(32,32),(1,56),(0,19)] := endPiece (transfer piece487 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece505 : checked node1 5 (some (0,![(5,45),(0,35),(7,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece506 : checked node568 6 none ![(9,41),(1,27),(15,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece503 (by decide) (by decide)
  · exact transfer piece504 (by decide) (by decide)
  · exact transfer piece505 (by decide) (by decide)
  · trivial

private theorem piece507 : checked node569 6 (some (0,![(13,37),(7,21),(21,56),(5,56)])) ![(9,41),(1,27),(15,56),(0,0)] := endPiece (transfer piece506 (by decide) (by decide))

private theorem piece508 : checked node570 7 none ![(17,33),(14,14),(29,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece507 (by decide) (by decide)

private theorem piece509 : checked node571 7 (some (0,![(21,29),(0,13),(35,53),(25,43)])) ![(17,33),(14,14),(29,56),(15,53)] := endPiece (transfer piece508 (by decide) (by decide))

private theorem piece510 : checked node578 8 none ![(24,25),(3,5),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece509 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece511 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(3,5),(42,46),(34,34)] := endPiece (transfer piece510 (by decide) (by decide))

private theorem piece512 : checked node580 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(3,5),(42,46),(34,34)] := splitPiece (transfer piece502 (by decide) (by decide)) (transfer piece511 (by decide) (by decide))

private theorem piece513 : checked node581 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,5),(42,46),(34,34)] := splitPiece (transfer piece498 (by decide) (by decide)) (transfer piece512 (by decide) (by decide))

private theorem piece514 : checked node512 5 (some (0,![(7,49),(0,35),(7,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

private theorem piece515 : checked node563 4 (some (0,![(1,55),(25,39),(1,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece516 : checked node310 4 (some (0,![(1,55),(25,39),(1,56),(0,29)])) ![(1,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece517 : checked node565 4 (some (0,![(1,55),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece518 : checked node14 4 (some (0,![(1,55),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece519 : checked node566 5 none ![(3,53),(32,32),(1,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece515 (by decide) (by decide)
  · exact transfer piece516 (by decide) (by decide)
  · exact transfer piece517 (by decide) (by decide)
  · exact transfer piece518 (by decide) (by decide)

private theorem piece520 : checked node567 5 (some (0,![(7,49),(0,35),(7,56),(0,9)])) ![(3,53),(32,32),(1,56),(0,19)] := endPiece (transfer piece519 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece521 : checked node1 5 (some (0,![(7,49),(0,35),(7,56),(0,9)])) ![(3,53),(0,41),(32,32),(0,19)] := by decide

private theorem piece522 : checked node568 6 none ![(11,45),(1,27),(15,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece514 (by decide) (by decide)
  · exact transfer piece520 (by decide) (by decide)
  · exact transfer piece521 (by decide) (by decide)
  · trivial

private theorem piece523 : checked node569 6 (some (0,![(15,41),(7,21),(21,56),(5,56)])) ![(11,45),(1,27),(15,56),(0,0)] := endPiece (transfer piece522 (by decide) (by decide))

private theorem piece524 : checked node570 7 none ![(19,37),(14,14),(29,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece523 (by decide) (by decide)

private theorem piece525 : checked node571 7 (some (0,![(23,33),(0,13),(35,53),(25,43)])) ![(19,37),(14,14),(29,56),(15,53)] := endPiece (transfer piece524 (by decide) (by decide))

private theorem piece526 : checked node578 8 none ![(26,29),(0,5),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece525 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece527 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(0,5),(42,46),(34,34)] := endPiece (transfer piece526 (by decide) (by decide))

private theorem piece528 : checked node582 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(42,46),(34,34)] := splitPiece (transfer piece513 (by decide) (by decide)) (transfer piece527 (by decide) (by decide))

private theorem piece529 : checked node583 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(36,46),(34,34)] := splitPiece (transfer piece394 (by decide) (by decide)) (transfer piece528 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece530 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(36,41),(34,34)] := by decide

private theorem piece531 : checked node571 7 (some (0,![(19,29),(0,21),(31,56),(19,49)])) ![(15,33),(14,14),(25,56),(9,56)] := endPiece (transfer piece492 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece532 : checked node572 7 (some (0,![(19,29),(0,21),(31,56),(19,49)])) ![(15,33),(0,27),(25,56),(14,14)] := by decide

private theorem piece533 : checked node573 8 none ![(23,25),(3,13),(39,49),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece531 (by decide) (by decide)
  · trivial
  · exact transfer piece532 (by decide) (by decide)

private theorem piece534 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(6,10),(42,46),(34,34)] := midPiece (transfer piece533 (by decide) (by decide))

private theorem piece535 : checked node571 7 (some (0,![(21,29),(0,17),(35,53),(25,43)])) ![(17,33),(14,14),(29,56),(15,53)] := endPiece (transfer piece508 (by decide) (by decide))

private theorem piece536 : checked node578 8 none ![(24,25),(6,10),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece535 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece537 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(6,10),(42,46),(34,34)] := endPiece (transfer piece536 (by decide) (by decide))

private theorem piece538 : checked node580 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(6,10),(42,46),(34,34)] := splitPiece (transfer piece534 (by decide) (by decide)) (transfer piece537 (by decide) (by decide))

private theorem piece539 : checked node571 7 (some (0,![(23,33),(0,17),(35,53),(25,43)])) ![(19,37),(14,14),(29,56),(15,53)] := endPiece (transfer piece524 (by decide) (by decide))

private theorem piece540 : checked node578 8 none ![(26,29),(6,10),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece539 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece541 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(6,10),(42,46),(34,34)] := endPiece (transfer piece540 (by decide) (by decide))

private theorem piece542 : checked node584 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(42,46),(34,34)] := splitPiece (transfer piece538 (by decide) (by decide)) (transfer piece541 (by decide) (by decide))

private theorem piece543 : checked node585 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(36,46),(34,34)] := splitPiece (transfer piece530 (by decide) (by decide)) (transfer piece542 (by decide) (by decide))

private theorem piece544 : checked node586 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,10),(36,46),(34,34)] := splitPiece (transfer piece529 (by decide) (by decide)) (transfer piece543 (by decide) (by decide))

private theorem piece545 : checked node512 5 (some (0,![(11,55),(0,35),(1,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

private theorem piece546 : checked node563 4 (some (0,![(3,55),(25,39),(1,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece547 : checked node310 4 (some (0,![(3,55),(25,39),(1,56),(0,29)])) ![(1,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece548 : checked node565 4 (some (0,![(3,55),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece549 : checked node14 4 (some (0,![(3,55),(25,39),(1,56),(0,29)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece550 : checked node566 5 none ![(7,55),(32,32),(1,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece546 (by decide) (by decide)
  · exact transfer piece547 (by decide) (by decide)
  · exact transfer piece548 (by decide) (by decide)
  · exact transfer piece549 (by decide) (by decide)

private theorem piece551 : checked node567 5 (some (0,![(11,55),(0,35),(1,56),(0,9)])) ![(7,55),(32,32),(1,56),(0,19)] := endPiece (transfer piece550 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece552 : checked node1 5 (some (0,![(11,55),(0,35),(1,56),(0,9)])) ![(7,55),(0,41),(32,32),(0,19)] := by decide

private theorem piece553 : checked node568 6 none ![(15,53),(1,27),(9,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece545 (by decide) (by decide)
  · exact transfer piece551 (by decide) (by decide)
  · exact transfer piece552 (by decide) (by decide)
  · trivial

private theorem piece554 : checked node569 6 (some (0,![(19,49),(7,21),(15,56),(5,56)])) ![(15,53),(1,27),(9,56),(0,0)] := endPiece (transfer piece553 (by decide) (by decide))

private theorem piece555 : checked node570 7 none ![(23,45),(14,14),(23,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece554 (by decide) (by decide)

private theorem piece556 : checked node571 7 (some (0,![(27,41),(0,17),(29,53),(25,43)])) ![(23,45),(14,14),(23,56),(15,53)] := endPiece (transfer piece555 (by decide) (by decide))

private theorem piece557 : checked node578 8 none ![(30,38),(0,10),(36,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece556 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece558 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(30,38),(0,10),(36,46),(34,34)] := endPiece (transfer piece557 (by decide) (by decide))

private theorem piece559 : checked node587 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(0,10),(36,46),(34,34)] := splitPiece (transfer piece544 (by decide) (by decide)) (transfer piece558 (by decide) (by decide))

private theorem piece560 : checked node512 5 (some (0,![(3,45),(0,35),(7,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

private theorem piece561 : checked node567 5 (some (0,![(3,45),(0,35),(7,56),(0,9)])) ![(1,49),(32,32),(1,56),(0,19)] := endPiece (transfer piece487 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece562 : checked node1 5 (some (0,![(3,45),(0,35),(7,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece563 : checked node568 6 none ![(7,41),(1,27),(15,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece560 (by decide) (by decide)
  · exact transfer piece561 (by decide) (by decide)
  · exact transfer piece562 (by decide) (by decide)
  · trivial

private theorem piece564 : checked node569 6 (some (0,![(11,37),(7,21),(21,56),(0,56)])) ![(7,41),(1,27),(15,56),(0,0)] := endPiece (transfer piece563 (by decide) (by decide))

private theorem piece565 : checked node570 7 none ![(15,33),(14,14),(29,56),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece564 (by decide) (by decide)

private theorem piece566 : checked node571 7 (some (0,![(19,29),(0,13),(35,56),(19,49)])) ![(15,33),(14,14),(29,56),(9,56)] := endPiece (transfer piece565 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece567 : checked node572 7 (some (0,![(19,29),(0,13),(35,56),(19,49)])) ![(15,33),(0,19),(29,56),(14,14)] := by decide

private theorem piece568 : checked node573 8 none ![(23,25),(0,5),(43,55),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece566 (by decide) (by decide)
  · trivial
  · exact transfer piece567 (by decide) (by decide)

private theorem piece569 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(0,2),(47,51),(34,34)] := midPiece (transfer piece568 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece570 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(0,2),(47,51),(34,34)] := by decide

private theorem piece571 : checked node577 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,2),(47,51),(34,34)] := splitPiece (transfer piece569 (by decide) (by decide)) (transfer piece570 (by decide) (by decide))

private theorem piece572 : checked node571 7 (some (0,![(19,29),(0,17),(35,56),(19,49)])) ![(15,33),(14,14),(29,56),(9,56)] := endPiece (transfer piece565 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece573 : checked node572 7 (some (0,![(19,29),(0,17),(35,56),(19,49)])) ![(15,33),(0,23),(29,56),(14,14)] := by decide

private theorem piece574 : checked node573 8 none ![(23,25),(0,9),(43,55),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece572 (by decide) (by decide)
  · trivial
  · exact transfer piece573 (by decide) (by decide)

private theorem piece575 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(3,5),(47,51),(34,34)] := midPiece (transfer piece574 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece576 : checked node0 5 none ![(32,32),(0,41),(5,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece577 : checked node449 5 none ![(32,32),(0,20),(31,56),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece578 : checked node590 5 none ![(32,32),(21,31),(31,43),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece579 : checked node70 5 none ![(32,32),(21,31),(31,37),(10,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece580 : checked node19 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece581 : checked node19 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece582 : checked node19 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece583 : checked node465 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece584 : checked node471 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece585 : checked node472 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece583 (by decide) (by decide)) (transfer piece584 (by decide) (by decide))

private theorem piece586 : checked node473 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece582 (by decide) (by decide)) (transfer piece585 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece587 : checked node19 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece588 : checked node484 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece589 : checked node489 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece590 : checked node490 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece588 (by decide) (by decide)) (transfer piece589 (by decide) (by decide))

private theorem piece591 : checked node491 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece587 (by decide) (by decide)) (transfer piece590 (by decide) (by decide))

private theorem piece592 : checked node492 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece586 (by decide) (by decide)) (transfer piece591 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece593 : checked node14 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece594 : checked node493 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece592 (by decide) (by decide)) (transfer piece593 (by decide) (by decide))

private theorem piece595 : checked node494 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece581 (by decide) (by decide)) (transfer piece594 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece596 : checked node14 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece597 : checked node495 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece595 (by decide) (by decide)) (transfer piece596 (by decide) (by decide))

private theorem piece598 : checked node496 4 (some (1,![(31,33),(17,29),(35,47),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece580 (by decide) (by decide)) (transfer piece597 (by decide) (by decide))

private theorem piece599 : checked node497 5 none ![(32,32),(21,26),(38,43),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece598 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece600 : checked node595 5 none ![(32,32),(27,31),(38,43),(10,19)] := by decide

private theorem piece601 : checked node596 5 none ![(32,32),(21,31),(38,43),(10,19)] := splitPiece (transfer piece599 (by decide) (by decide)) (transfer piece600 (by decide) (by decide))

private theorem piece602 : checked node597 5 none ![(32,32),(21,31),(31,43),(10,19)] := splitPiece (transfer piece579 (by decide) (by decide)) (transfer piece601 (by decide) (by decide))

private theorem piece603 : checked node598 5 none ![(32,32),(21,31),(31,43),(0,19)] := splitPiece (transfer piece578 (by decide) (by decide)) (transfer piece602 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece604 : checked node599 5 none ![(32,32),(32,41),(31,43),(0,19)] := by decide

private theorem piece605 : checked node600 5 none ![(32,32),(21,41),(31,43),(0,19)] := splitPiece (transfer piece603 (by decide) (by decide)) (transfer piece604 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece606 : checked node452 5 none ![(32,32),(21,31),(44,56),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece607 : checked node19 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece608 : checked node19 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece609 : checked node19 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece610 : checked node465 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece611 : checked node471 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece612 : checked node472 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece610 (by decide) (by decide)) (transfer piece611 (by decide) (by decide))

private theorem piece613 : checked node473 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece609 (by decide) (by decide)) (transfer piece612 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece614 : checked node19 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece615 : checked node484 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece616 : checked node489 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece617 : checked node490 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece615 (by decide) (by decide)) (transfer piece616 (by decide) (by decide))

private theorem piece618 : checked node491 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece614 (by decide) (by decide)) (transfer piece617 (by decide) (by decide))

private theorem piece619 : checked node492 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece613 (by decide) (by decide)) (transfer piece618 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece620 : checked node14 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece621 : checked node493 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece619 (by decide) (by decide)) (transfer piece620 (by decide) (by decide))

private theorem piece622 : checked node494 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece608 (by decide) (by decide)) (transfer piece621 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece623 : checked node14 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece624 : checked node495 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece622 (by decide) (by decide)) (transfer piece623 (by decide) (by decide))

private theorem piece625 : checked node496 4 (some (1,![(31,33),(17,29),(41,53),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece607 (by decide) (by decide)) (transfer piece624 (by decide) (by decide))

private theorem piece626 : checked node497 5 none ![(32,32),(21,26),(44,50),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece625 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece627 : checked node501 5 none ![(32,32),(27,31),(44,50),(10,19)] := by decide

private theorem piece628 : checked node502 5 none ![(32,32),(21,31),(44,50),(10,19)] := splitPiece (transfer piece626 (by decide) (by decide)) (transfer piece627 (by decide) (by decide))

private theorem piece629 : checked node497 5 none ![(32,32),(21,26),(51,56),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece439 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece630 : checked node501 5 none ![(32,32),(27,31),(51,56),(10,19)] := by decide

private theorem piece631 : checked node502 5 none ![(32,32),(21,31),(51,56),(10,19)] := splitPiece (transfer piece629 (by decide) (by decide)) (transfer piece630 (by decide) (by decide))

private theorem piece632 : checked node601 5 none ![(32,32),(21,31),(44,56),(10,19)] := splitPiece (transfer piece628 (by decide) (by decide)) (transfer piece631 (by decide) (by decide))

private theorem piece633 : checked node602 5 none ![(32,32),(21,31),(44,56),(0,19)] := splitPiece (transfer piece606 (by decide) (by decide)) (transfer piece632 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece634 : checked node507 5 none ![(32,32),(32,41),(44,56),(0,19)] := by decide

private theorem piece635 : checked node603 5 none ![(32,32),(21,41),(44,56),(0,19)] := splitPiece (transfer piece633 (by decide) (by decide)) (transfer piece634 (by decide) (by decide))

private theorem piece636 : checked node604 5 none ![(32,32),(21,41),(31,56),(0,19)] := splitPiece (transfer piece605 (by decide) (by decide)) (transfer piece635 (by decide) (by decide))

private theorem piece637 : checked node605 5 none ![(32,32),(0,41),(31,56),(0,19)] := splitPiece (transfer piece577 (by decide) (by decide)) (transfer piece636 (by decide) (by decide))

private theorem piece638 : checked node606 5 none ![(32,32),(0,41),(5,56),(0,19)] := splitPiece (transfer piece576 (by decide) (by decide)) (transfer piece637 (by decide) (by decide))

private theorem piece639 : checked node607 5 (some (0,![(5,45),(0,35),(11,56),(0,9)])) ![(32,32),(0,41),(5,56),(0,19)] := endPiece (transfer piece638 (by decide) (by decide))

private theorem piece640 : checked node566 5 none ![(1,49),(32,32),(5,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece483 (by decide) (by decide)
  · exact transfer piece484 (by decide) (by decide)
  · exact transfer piece485 (by decide) (by decide)
  · exact transfer piece486 (by decide) (by decide)

private theorem piece641 : checked node567 5 (some (0,![(5,45),(0,35),(11,56),(0,9)])) ![(1,49),(32,32),(5,56),(0,19)] := endPiece (transfer piece640 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece642 : checked node1 5 (some (0,![(5,45),(0,35),(11,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece643 : checked node608 6 none ![(9,41),(1,27),(19,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece639 (by decide) (by decide)
  · exact transfer piece641 (by decide) (by decide)
  · exact transfer piece642 (by decide) (by decide)
  · trivial

private theorem piece644 : checked node609 6 (some (0,![(13,37),(7,21),(25,56),(5,56)])) ![(9,41),(1,27),(19,56),(0,0)] := endPiece (transfer piece643 (by decide) (by decide))

private theorem piece645 : checked node610 7 none ![(17,33),(14,14),(33,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece644 (by decide) (by decide)

private theorem piece646 : checked node611 7 (some (0,![(21,29),(0,13),(39,56),(25,43)])) ![(17,33),(14,14),(33,56),(15,53)] := endPiece (transfer piece645 (by decide) (by decide))

private theorem piece647 : checked node612 8 none ![(24,25),(3,5),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece646 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece648 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(3,5),(47,51),(34,34)] := endPiece (transfer piece647 (by decide) (by decide))

private theorem piece649 : checked node614 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(3,5),(47,51),(34,34)] := splitPiece (transfer piece575 (by decide) (by decide)) (transfer piece648 (by decide) (by decide))

private theorem piece650 : checked node615 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,5),(47,51),(34,34)] := splitPiece (transfer piece571 (by decide) (by decide)) (transfer piece649 (by decide) (by decide))

private theorem piece651 : checked node607 5 (some (0,![(7,49),(0,35),(11,56),(0,9)])) ![(32,32),(0,41),(5,56),(0,19)] := endPiece (transfer piece638 (by decide) (by decide))

private theorem piece652 : checked node566 5 none ![(3,53),(32,32),(5,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece515 (by decide) (by decide)
  · exact transfer piece516 (by decide) (by decide)
  · exact transfer piece517 (by decide) (by decide)
  · exact transfer piece518 (by decide) (by decide)

private theorem piece653 : checked node567 5 (some (0,![(7,49),(0,35),(11,56),(0,9)])) ![(3,53),(32,32),(5,56),(0,19)] := endPiece (transfer piece652 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece654 : checked node1 5 (some (0,![(7,49),(0,35),(11,56),(0,9)])) ![(3,53),(0,41),(32,32),(0,19)] := by decide

private theorem piece655 : checked node608 6 none ![(11,45),(1,27),(19,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece651 (by decide) (by decide)
  · exact transfer piece653 (by decide) (by decide)
  · exact transfer piece654 (by decide) (by decide)
  · trivial

private theorem piece656 : checked node609 6 (some (0,![(15,41),(7,21),(25,56),(5,56)])) ![(11,45),(1,27),(19,56),(0,0)] := endPiece (transfer piece655 (by decide) (by decide))

private theorem piece657 : checked node610 7 none ![(19,37),(14,14),(33,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece656 (by decide) (by decide)

private theorem piece658 : checked node611 7 (some (0,![(23,33),(0,13),(39,56),(25,43)])) ![(19,37),(14,14),(33,56),(15,53)] := endPiece (transfer piece657 (by decide) (by decide))

private theorem piece659 : checked node612 8 none ![(26,29),(0,5),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece658 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece660 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(0,5),(47,51),(34,34)] := endPiece (transfer piece659 (by decide) (by decide))

private theorem piece661 : checked node616 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(47,51),(34,34)] := splitPiece (transfer piece650 (by decide) (by decide)) (transfer piece660 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece662 : checked node0 5 none ![(32,32),(0,41),(7,31),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece663 : checked node449 5 none ![(32,32),(0,20),(32,56),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece664 : checked node590 5 none ![(32,32),(21,31),(32,44),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece665 : checked node70 5 none ![(32,32),(21,31),(32,38),(10,19)] := by decide

private theorem piece666 : checked node497 5 none ![(32,32),(21,26),(39,44),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece598 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece667 : checked node595 5 none ![(32,32),(27,31),(39,44),(10,19)] := by decide

private theorem piece668 : checked node596 5 none ![(32,32),(21,31),(39,44),(10,19)] := splitPiece (transfer piece666 (by decide) (by decide)) (transfer piece667 (by decide) (by decide))

private theorem piece669 : checked node617 5 none ![(32,32),(21,31),(32,44),(10,19)] := splitPiece (transfer piece665 (by decide) (by decide)) (transfer piece668 (by decide) (by decide))

private theorem piece670 : checked node618 5 none ![(32,32),(21,31),(32,44),(0,19)] := splitPiece (transfer piece664 (by decide) (by decide)) (transfer piece669 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece671 : checked node599 5 none ![(32,32),(32,41),(32,44),(0,19)] := by decide

private theorem piece672 : checked node619 5 none ![(32,32),(21,41),(32,44),(0,19)] := splitPiece (transfer piece670 (by decide) (by decide)) (transfer piece671 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece673 : checked node452 5 none ![(32,32),(21,31),(45,56),(0,9)] := by decide

private theorem piece674 : checked node497 5 none ![(32,32),(21,26),(45,50),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece625 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece675 : checked node501 5 none ![(32,32),(27,31),(45,50),(10,19)] := by decide

private theorem piece676 : checked node502 5 none ![(32,32),(21,31),(45,50),(10,19)] := splitPiece (transfer piece674 (by decide) (by decide)) (transfer piece675 (by decide) (by decide))

private theorem piece677 : checked node601 5 none ![(32,32),(21,31),(45,56),(10,19)] := splitPiece (transfer piece676 (by decide) (by decide)) (transfer piece631 (by decide) (by decide))

private theorem piece678 : checked node602 5 none ![(32,32),(21,31),(45,56),(0,19)] := splitPiece (transfer piece673 (by decide) (by decide)) (transfer piece677 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece679 : checked node507 5 none ![(32,32),(32,41),(45,56),(0,19)] := by decide

private theorem piece680 : checked node603 5 none ![(32,32),(21,41),(45,56),(0,19)] := splitPiece (transfer piece678 (by decide) (by decide)) (transfer piece679 (by decide) (by decide))

private theorem piece681 : checked node620 5 none ![(32,32),(21,41),(32,56),(0,19)] := splitPiece (transfer piece672 (by decide) (by decide)) (transfer piece680 (by decide) (by decide))

private theorem piece682 : checked node621 5 none ![(32,32),(0,41),(32,56),(0,19)] := splitPiece (transfer piece663 (by decide) (by decide)) (transfer piece681 (by decide) (by decide))

private theorem piece683 : checked node622 5 none ![(32,32),(0,41),(7,56),(0,19)] := splitPiece (transfer piece662 (by decide) (by decide)) (transfer piece682 (by decide) (by decide))

private theorem piece684 : checked node623 5 (some (0,![(3,45),(0,35),(13,56),(0,9)])) ![(32,32),(0,41),(7,56),(0,19)] := endPiece (transfer piece683 (by decide) (by decide))

private theorem piece685 : checked node566 5 none ![(1,49),(32,32),(7,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece483 (by decide) (by decide)
  · exact transfer piece484 (by decide) (by decide)
  · exact transfer piece485 (by decide) (by decide)
  · exact transfer piece486 (by decide) (by decide)

private theorem piece686 : checked node567 5 (some (0,![(3,45),(0,35),(13,56),(0,9)])) ![(1,49),(32,32),(7,56),(0,19)] := endPiece (transfer piece685 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece687 : checked node1 5 (some (0,![(3,45),(0,35),(13,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece688 : checked node624 6 none ![(7,41),(1,27),(21,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece684 (by decide) (by decide)
  · exact transfer piece686 (by decide) (by decide)
  · exact transfer piece687 (by decide) (by decide)
  · trivial

private theorem piece689 : checked node625 6 (some (0,![(11,37),(7,21),(27,56),(0,56)])) ![(7,41),(1,27),(21,56),(0,0)] := endPiece (transfer piece688 (by decide) (by decide))

private theorem piece690 : checked node626 7 none ![(15,33),(14,14),(35,56),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece689 (by decide) (by decide)

private theorem piece691 : checked node627 7 (some (0,![(19,29),(0,13),(41,56),(19,49)])) ![(15,33),(14,14),(35,56),(9,56)] := endPiece (transfer piece690 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece692 : checked node572 7 (some (0,![(19,29),(0,13),(41,56),(19,49)])) ![(15,33),(0,19),(35,56),(14,14)] := by decide

private theorem piece693 : checked node628 8 none ![(23,25),(0,5),(49,56),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece691 (by decide) (by decide)
  · trivial
  · exact transfer piece692 (by decide) (by decide)

private theorem piece694 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(0,2),(52,56),(34,34)] := midPiece (transfer piece693 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece695 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(0,2),(52,56),(34,34)] := by decide

private theorem piece696 : checked node630 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,2),(52,56),(34,34)] := splitPiece (transfer piece694 (by decide) (by decide)) (transfer piece695 (by decide) (by decide))

private theorem piece697 : checked node627 7 (some (0,![(19,29),(0,17),(41,56),(19,49)])) ![(15,33),(14,14),(35,56),(9,56)] := endPiece (transfer piece690 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece698 : checked node572 7 (some (0,![(19,29),(0,17),(41,56),(19,49)])) ![(15,33),(0,23),(35,56),(14,14)] := by decide

private theorem piece699 : checked node628 8 none ![(23,25),(0,9),(49,56),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece697 (by decide) (by decide)
  · trivial
  · exact transfer piece698 (by decide) (by decide)

private theorem piece700 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(3,5),(52,56),(34,34)] := midPiece (transfer piece699 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece701 : checked node0 5 none ![(32,32),(0,41),(11,33),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece702 : checked node449 5 none ![(32,32),(0,20),(34,56),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece703 : checked node590 5 none ![(32,32),(21,31),(34,45),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece704 : checked node18 5 none ![(32,32),(21,31),(34,39),(10,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece705 : checked node19 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece706 : checked node19 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece707 : checked node19 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece708 : checked node465 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece709 : checked node471 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece710 : checked node472 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece708 (by decide) (by decide)) (transfer piece709 (by decide) (by decide))

private theorem piece711 : checked node473 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece707 (by decide) (by decide)) (transfer piece710 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece712 : checked node19 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece713 : checked node484 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece714 : checked node489 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece715 : checked node490 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece713 (by decide) (by decide)) (transfer piece714 (by decide) (by decide))

private theorem piece716 : checked node491 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece712 (by decide) (by decide)) (transfer piece715 (by decide) (by decide))

private theorem piece717 : checked node492 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece711 (by decide) (by decide)) (transfer piece716 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece718 : checked node14 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece719 : checked node493 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece717 (by decide) (by decide)) (transfer piece718 (by decide) (by decide))

private theorem piece720 : checked node494 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece706 (by decide) (by decide)) (transfer piece719 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece721 : checked node14 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece722 : checked node495 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece720 (by decide) (by decide)) (transfer piece721 (by decide) (by decide))

private theorem piece723 : checked node496 4 (some (1,![(31,33),(17,29),(37,49),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece705 (by decide) (by decide)) (transfer piece722 (by decide) (by decide))

private theorem piece724 : checked node497 5 none ![(32,32),(21,26),(40,45),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece723 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece725 : checked node595 5 none ![(32,32),(27,31),(40,45),(10,19)] := by decide

private theorem piece726 : checked node596 5 none ![(32,32),(21,31),(40,45),(10,19)] := splitPiece (transfer piece724 (by decide) (by decide)) (transfer piece725 (by decide) (by decide))

private theorem piece727 : checked node631 5 none ![(32,32),(21,31),(34,45),(10,19)] := splitPiece (transfer piece704 (by decide) (by decide)) (transfer piece726 (by decide) (by decide))

private theorem piece728 : checked node632 5 none ![(32,32),(21,31),(34,45),(0,19)] := splitPiece (transfer piece703 (by decide) (by decide)) (transfer piece727 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece729 : checked node599 5 none ![(32,32),(32,41),(34,45),(0,19)] := by decide

private theorem piece730 : checked node633 5 none ![(32,32),(21,41),(34,45),(0,19)] := splitPiece (transfer piece728 (by decide) (by decide)) (transfer piece729 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece731 : checked node452 5 none ![(32,32),(21,31),(46,56),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece732 : checked node19 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,39),(40,40),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece733 : checked node19 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,23),(40,40),(20,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece734 : checked node19 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,32),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece735 : checked node465 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,32),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece736 : checked node471 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,32),(12,15),(40,40),(35,39)] := by decide

private theorem piece737 : checked node472 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,32),(7,15),(40,40),(35,39)] := splitPiece (transfer piece735 (by decide) (by decide)) (transfer piece736 (by decide) (by decide))

private theorem piece738 : checked node473 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,32),(7,15),(40,40),(30,39)] := splitPiece (transfer piece734 (by decide) (by decide)) (transfer piece737 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece739 : checked node19 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(33,39),(7,15),(40,40),(30,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece740 : checked node484 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(33,39),(7,11),(40,40),(35,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece741 : checked node489 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(33,39),(12,15),(40,40),(35,39)] := by decide

private theorem piece742 : checked node490 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(33,39),(7,15),(40,40),(35,39)] := splitPiece (transfer piece740 (by decide) (by decide)) (transfer piece741 (by decide) (by decide))

private theorem piece743 : checked node491 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(33,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece739 (by decide) (by decide)) (transfer piece742 (by decide) (by decide))

private theorem piece744 : checked node492 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,15),(40,40),(30,39)] := splitPiece (transfer piece738 (by decide) (by decide)) (transfer piece743 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece745 : checked node14 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(16,23),(40,40),(30,39)] := by decide

private theorem piece746 : checked node493 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,23),(40,40),(30,39)] := splitPiece (transfer piece744 (by decide) (by decide)) (transfer piece745 (by decide) (by decide))

private theorem piece747 : checked node494 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,23),(40,40),(20,39)] := splitPiece (transfer piece733 (by decide) (by decide)) (transfer piece746 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece748 : checked node14 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(24,39),(40,40),(20,39)] := by decide

private theorem piece749 : checked node495 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,39),(40,40),(20,39)] := splitPiece (transfer piece747 (by decide) (by decide)) (transfer piece748 (by decide) (by decide))

private theorem piece750 : checked node496 4 (some (1,![(31,33),(17,29),(43,56),(5,25)])) ![(25,39),(7,39),(40,40),(0,39)] := splitPiece (transfer piece732 (by decide) (by decide)) (transfer piece749 (by decide) (by decide))

private theorem piece751 : checked node497 5 none ![(32,32),(21,26),(46,56),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece750 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece752 : checked node501 5 none ![(32,32),(27,31),(46,56),(10,19)] := by decide

private theorem piece753 : checked node502 5 none ![(32,32),(21,31),(46,56),(10,19)] := splitPiece (transfer piece751 (by decide) (by decide)) (transfer piece752 (by decide) (by decide))

private theorem piece754 : checked node634 5 none ![(32,32),(21,31),(46,56),(0,19)] := splitPiece (transfer piece731 (by decide) (by decide)) (transfer piece753 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece755 : checked node507 5 none ![(32,32),(32,41),(46,56),(0,19)] := by decide

private theorem piece756 : checked node635 5 none ![(32,32),(21,41),(46,56),(0,19)] := splitPiece (transfer piece754 (by decide) (by decide)) (transfer piece755 (by decide) (by decide))

private theorem piece757 : checked node636 5 none ![(32,32),(21,41),(34,56),(0,19)] := splitPiece (transfer piece730 (by decide) (by decide)) (transfer piece756 (by decide) (by decide))

private theorem piece758 : checked node637 5 none ![(32,32),(0,41),(34,56),(0,19)] := splitPiece (transfer piece702 (by decide) (by decide)) (transfer piece757 (by decide) (by decide))

private theorem piece759 : checked node638 5 none ![(32,32),(0,41),(11,56),(0,19)] := splitPiece (transfer piece701 (by decide) (by decide)) (transfer piece758 (by decide) (by decide))

private theorem piece760 : checked node639 5 (some (0,![(5,45),(0,35),(17,56),(0,9)])) ![(32,32),(0,41),(11,56),(0,19)] := endPiece (transfer piece759 (by decide) (by decide))

private theorem piece761 : checked node563 4 (some (0,![(1,53),(25,39),(3,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece762 : checked node310 4 (some (0,![(1,53),(25,39),(3,56),(0,29)])) ![(1,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece763 : checked node565 4 (some (0,![(1,53),(25,39),(3,56),(0,29)])) ![(1,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece764 : checked node14 4 (some (0,![(1,53),(25,39),(3,56),(0,29)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece765 : checked node566 5 none ![(1,49),(32,32),(11,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece761 (by decide) (by decide)
  · exact transfer piece762 (by decide) (by decide)
  · exact transfer piece763 (by decide) (by decide)
  · exact transfer piece764 (by decide) (by decide)

private theorem piece766 : checked node567 5 (some (0,![(5,45),(0,35),(17,56),(0,9)])) ![(1,49),(32,32),(11,56),(0,19)] := endPiece (transfer piece765 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece767 : checked node1 5 (some (0,![(5,45),(0,35),(17,56),(0,9)])) ![(1,49),(0,41),(32,32),(0,19)] := by decide

private theorem piece768 : checked node640 6 none ![(9,41),(1,27),(25,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece760 (by decide) (by decide)
  · exact transfer piece766 (by decide) (by decide)
  · exact transfer piece767 (by decide) (by decide)
  · trivial

private theorem piece769 : checked node641 6 (some (0,![(13,37),(7,21),(31,56),(5,56)])) ![(9,41),(1,27),(25,56),(0,0)] := endPiece (transfer piece768 (by decide) (by decide))

private theorem piece770 : checked node642 7 none ![(17,33),(14,14),(39,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece769 (by decide) (by decide)

private theorem piece771 : checked node643 7 (some (0,![(21,29),(0,13),(45,56),(25,43)])) ![(17,33),(14,14),(39,56),(15,53)] := endPiece (transfer piece770 (by decide) (by decide))

private theorem piece772 : checked node644 8 none ![(24,25),(3,5),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece771 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece773 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(3,5),(52,56),(34,34)] := endPiece (transfer piece772 (by decide) (by decide))

private theorem piece774 : checked node646 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(3,5),(52,56),(34,34)] := splitPiece (transfer piece700 (by decide) (by decide)) (transfer piece773 (by decide) (by decide))

private theorem piece775 : checked node647 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(0,5),(52,56),(34,34)] := splitPiece (transfer piece696 (by decide) (by decide)) (transfer piece774 (by decide) (by decide))

private theorem piece776 : checked node639 5 (some (0,![(7,49),(0,35),(17,56),(0,9)])) ![(32,32),(0,41),(11,56),(0,19)] := endPiece (transfer piece759 (by decide) (by decide))

private theorem piece777 : checked node563 4 (some (0,![(1,55),(25,39),(3,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece778 : checked node310 4 (some (0,![(1,55),(25,39),(3,56),(0,29)])) ![(1,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece779 : checked node565 4 (some (0,![(1,55),(25,39),(3,56),(0,29)])) ![(1,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece780 : checked node14 4 (some (0,![(1,55),(25,39),(3,56),(0,29)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece781 : checked node566 5 none ![(3,53),(32,32),(11,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece777 (by decide) (by decide)
  · exact transfer piece778 (by decide) (by decide)
  · exact transfer piece779 (by decide) (by decide)
  · exact transfer piece780 (by decide) (by decide)

private theorem piece782 : checked node567 5 (some (0,![(7,49),(0,35),(17,56),(0,9)])) ![(3,53),(32,32),(11,56),(0,19)] := endPiece (transfer piece781 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece783 : checked node1 5 (some (0,![(7,49),(0,35),(17,56),(0,9)])) ![(3,53),(0,41),(32,32),(0,19)] := by decide

private theorem piece784 : checked node640 6 none ![(11,45),(1,27),(25,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece776 (by decide) (by decide)
  · exact transfer piece782 (by decide) (by decide)
  · exact transfer piece783 (by decide) (by decide)
  · trivial

private theorem piece785 : checked node641 6 (some (0,![(15,41),(7,21),(31,56),(5,56)])) ![(11,45),(1,27),(25,56),(0,0)] := endPiece (transfer piece784 (by decide) (by decide))

private theorem piece786 : checked node642 7 none ![(19,37),(14,14),(39,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece785 (by decide) (by decide)

private theorem piece787 : checked node643 7 (some (0,![(23,33),(0,13),(45,56),(25,43)])) ![(19,37),(14,14),(39,56),(15,53)] := endPiece (transfer piece786 (by decide) (by decide))

private theorem piece788 : checked node644 8 none ![(26,29),(0,5),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece787 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece789 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(0,5),(52,56),(34,34)] := endPiece (transfer piece788 (by decide) (by decide))

private theorem piece790 : checked node648 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(52,56),(34,34)] := splitPiece (transfer piece775 (by decide) (by decide)) (transfer piece789 (by decide) (by decide))

private theorem piece791 : checked node649 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,5),(47,56),(34,34)] := splitPiece (transfer piece661 (by decide) (by decide)) (transfer piece790 (by decide) (by decide))

private theorem piece792 : checked node571 7 (some (0,![(19,29),(0,21),(35,56),(19,49)])) ![(15,33),(14,14),(29,56),(9,56)] := endPiece (transfer piece565 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece793 : checked node572 7 (some (0,![(19,29),(0,21),(35,56),(19,49)])) ![(15,33),(0,27),(29,56),(14,14)] := by decide

private theorem piece794 : checked node573 8 none ![(23,25),(3,13),(43,55),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece792 (by decide) (by decide)
  · trivial
  · exact transfer piece793 (by decide) (by decide)

private theorem piece795 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(6,10),(47,51),(34,34)] := midPiece (transfer piece794 (by decide) (by decide))

private theorem piece796 : checked node611 7 (some (0,![(21,29),(0,17),(39,56),(25,43)])) ![(17,33),(14,14),(33,56),(15,53)] := endPiece (transfer piece645 (by decide) (by decide))

private theorem piece797 : checked node612 8 none ![(24,25),(6,10),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece796 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece798 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(6,10),(47,51),(34,34)] := endPiece (transfer piece797 (by decide) (by decide))

private theorem piece799 : checked node614 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(6,10),(47,51),(34,34)] := splitPiece (transfer piece795 (by decide) (by decide)) (transfer piece798 (by decide) (by decide))

private theorem piece800 : checked node611 7 (some (0,![(23,33),(0,17),(39,56),(25,43)])) ![(19,37),(14,14),(33,56),(15,53)] := endPiece (transfer piece657 (by decide) (by decide))

private theorem piece801 : checked node612 8 none ![(26,29),(6,10),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece800 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece802 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(6,10),(47,51),(34,34)] := endPiece (transfer piece801 (by decide) (by decide))

private theorem piece803 : checked node650 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(47,51),(34,34)] := splitPiece (transfer piece799 (by decide) (by decide)) (transfer piece802 (by decide) (by decide))

private theorem piece804 : checked node627 7 (some (0,![(19,29),(0,21),(41,56),(19,49)])) ![(15,33),(14,14),(35,56),(9,56)] := endPiece (transfer piece690 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece805 : checked node572 7 (some (0,![(19,29),(0,21),(41,56),(19,49)])) ![(15,33),(0,27),(35,56),(14,14)] := by decide

private theorem piece806 : checked node628 8 none ![(23,25),(3,13),(49,56),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece804 (by decide) (by decide)
  · trivial
  · exact transfer piece805 (by decide) (by decide)

private theorem piece807 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(6,10),(52,56),(34,34)] := midPiece (transfer piece806 (by decide) (by decide))

private theorem piece808 : checked node643 7 (some (0,![(21,29),(0,17),(45,56),(25,43)])) ![(17,33),(14,14),(39,56),(15,53)] := endPiece (transfer piece770 (by decide) (by decide))

private theorem piece809 : checked node644 8 none ![(24,25),(6,10),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece808 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece810 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(6,10),(52,56),(34,34)] := endPiece (transfer piece809 (by decide) (by decide))

private theorem piece811 : checked node646 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(6,10),(52,56),(34,34)] := splitPiece (transfer piece807 (by decide) (by decide)) (transfer piece810 (by decide) (by decide))

private theorem piece812 : checked node643 7 (some (0,![(23,33),(0,17),(45,56),(25,43)])) ![(19,37),(14,14),(39,56),(15,53)] := endPiece (transfer piece786 (by decide) (by decide))

private theorem piece813 : checked node644 8 none ![(26,29),(6,10),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece812 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece814 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(6,10),(52,56),(34,34)] := endPiece (transfer piece813 (by decide) (by decide))

private theorem piece815 : checked node651 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(52,56),(34,34)] := splitPiece (transfer piece811 (by decide) (by decide)) (transfer piece814 (by decide) (by decide))

private theorem piece816 : checked node652 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(6,10),(47,56),(34,34)] := splitPiece (transfer piece803 (by decide) (by decide)) (transfer piece815 (by decide) (by decide))

private theorem piece817 : checked node653 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(0,10),(47,56),(34,34)] := splitPiece (transfer piece791 (by decide) (by decide)) (transfer piece816 (by decide) (by decide))

private theorem piece818 : checked node607 5 (some (0,![(11,55),(0,35),(11,56),(0,9)])) ![(32,32),(0,41),(5,56),(0,19)] := endPiece (transfer piece638 (by decide) (by decide))

private theorem piece819 : checked node566 5 none ![(7,55),(32,32),(5,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece546 (by decide) (by decide)
  · exact transfer piece547 (by decide) (by decide)
  · exact transfer piece548 (by decide) (by decide)
  · exact transfer piece549 (by decide) (by decide)

private theorem piece820 : checked node567 5 (some (0,![(11,55),(0,35),(11,56),(0,9)])) ![(7,55),(32,32),(5,56),(0,19)] := endPiece (transfer piece819 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece821 : checked node1 5 (some (0,![(11,55),(0,35),(11,56),(0,9)])) ![(7,55),(0,41),(32,32),(0,19)] := by decide

private theorem piece822 : checked node608 6 none ![(15,53),(1,27),(19,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece818 (by decide) (by decide)
  · exact transfer piece820 (by decide) (by decide)
  · exact transfer piece821 (by decide) (by decide)
  · trivial

private theorem piece823 : checked node609 6 (some (0,![(19,49),(7,21),(25,56),(5,56)])) ![(15,53),(1,27),(19,56),(0,0)] := endPiece (transfer piece822 (by decide) (by decide))

private theorem piece824 : checked node610 7 none ![(23,45),(14,14),(33,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece823 (by decide) (by decide)

private theorem piece825 : checked node611 7 (some (0,![(27,41),(0,17),(39,56),(25,43)])) ![(23,45),(14,14),(33,56),(15,53)] := endPiece (transfer piece824 (by decide) (by decide))

private theorem piece826 : checked node612 8 none ![(30,38),(0,10),(47,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece825 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece827 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(30,38),(0,10),(47,56),(34,34)] := endPiece (transfer piece826 (by decide) (by decide))

private theorem piece828 : checked node654 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(0,10),(47,56),(34,34)] := splitPiece (transfer piece817 (by decide) (by decide)) (transfer piece827 (by decide) (by decide))

private theorem piece829 : checked node655 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(0,10),(36,56),(34,34)] := splitPiece (transfer piece559 (by decide) (by decide)) (transfer piece828 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece830 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,20),(36,41),(34,34)] := by decide

private theorem piece831 : checked node571 7 (some (0,![(19,29),(0,27),(31,56),(19,49)])) ![(15,33),(14,14),(25,56),(9,56)] := endPiece (transfer piece492 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece832 : checked node661 7 (some (0,![(19,29),(0,27),(31,56),(19,49)])) ![(15,33),(0,33),(25,56),(14,14)] := by decide

private theorem piece833 : checked node662 8 none ![(23,25),(7,19),(39,49),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece831 (by decide) (by decide)
  · trivial
  · exact transfer piece832 (by decide) (by decide)

private theorem piece834 : checked node663 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(11,15),(42,46),(34,34)] := midPiece (transfer piece833 (by decide) (by decide))

private theorem piece835 : checked node571 7 (some (0,![(21,29),(3,23),(35,53),(25,43)])) ![(17,33),(14,14),(29,56),(15,53)] := endPiece (transfer piece508 (by decide) (by decide))

private theorem piece836 : checked node578 8 none ![(24,25),(11,15),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece835 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece837 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(11,15),(42,46),(34,34)] := endPiece (transfer piece836 (by decide) (by decide))

private theorem piece838 : checked node664 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(11,15),(42,46),(34,34)] := splitPiece (transfer piece834 (by decide) (by decide)) (transfer piece837 (by decide) (by decide))

private theorem piece839 : checked node571 7 (some (0,![(23,33),(3,23),(35,53),(25,43)])) ![(19,37),(14,14),(29,56),(15,53)] := endPiece (transfer piece524 (by decide) (by decide))

private theorem piece840 : checked node578 8 none ![(26,29),(11,15),(42,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece839 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece841 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(11,15),(42,46),(34,34)] := endPiece (transfer piece840 (by decide) (by decide))

private theorem piece842 : checked node665 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,15),(42,46),(34,34)] := splitPiece (transfer piece838 (by decide) (by decide)) (transfer piece841 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece843 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(16,20),(42,46),(34,34)] := by decide

private theorem piece844 : checked node666 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,20),(42,46),(34,34)] := splitPiece (transfer piece842 (by decide) (by decide)) (transfer piece843 (by decide) (by decide))

private theorem piece845 : checked node667 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,20),(36,46),(34,34)] := splitPiece (transfer piece830 (by decide) (by decide)) (transfer piece844 (by decide) (by decide))

private theorem piece846 : checked node571 7 (some (0,![(27,41),(3,27),(29,53),(25,43)])) ![(23,45),(14,14),(23,56),(15,53)] := endPiece (transfer piece555 (by decide) (by decide))

private theorem piece847 : checked node578 8 none ![(30,38),(11,20),(36,46),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece846 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece848 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(30,38),(11,20),(36,46),(34,34)] := endPiece (transfer piece847 (by decide) (by decide))

private theorem piece849 : checked node668 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(11,20),(36,46),(34,34)] := splitPiece (transfer piece845 (by decide) (by decide)) (transfer piece848 (by decide) (by decide))

private theorem piece850 : checked node571 7 (some (0,![(19,29),(0,27),(35,56),(19,49)])) ![(15,33),(14,14),(29,56),(9,56)] := endPiece (transfer piece565 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece851 : checked node661 7 (some (0,![(19,29),(0,27),(35,56),(19,49)])) ![(15,33),(0,33),(29,56),(14,14)] := by decide

private theorem piece852 : checked node662 8 none ![(23,25),(7,19),(43,55),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece850 (by decide) (by decide)
  · trivial
  · exact transfer piece851 (by decide) (by decide)

private theorem piece853 : checked node663 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(11,15),(47,51),(34,34)] := midPiece (transfer piece852 (by decide) (by decide))

private theorem piece854 : checked node611 7 (some (0,![(21,29),(3,23),(39,56),(25,43)])) ![(17,33),(14,14),(33,56),(15,53)] := endPiece (transfer piece645 (by decide) (by decide))

private theorem piece855 : checked node612 8 none ![(24,25),(11,15),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece854 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece856 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(11,15),(47,51),(34,34)] := endPiece (transfer piece855 (by decide) (by decide))

private theorem piece857 : checked node669 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(11,15),(47,51),(34,34)] := splitPiece (transfer piece853 (by decide) (by decide)) (transfer piece856 (by decide) (by decide))

private theorem piece858 : checked node611 7 (some (0,![(23,33),(3,23),(39,56),(25,43)])) ![(19,37),(14,14),(33,56),(15,53)] := endPiece (transfer piece657 (by decide) (by decide))

private theorem piece859 : checked node612 8 none ![(26,29),(11,15),(47,51),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece858 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece860 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(11,15),(47,51),(34,34)] := endPiece (transfer piece859 (by decide) (by decide))

private theorem piece861 : checked node670 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,15),(47,51),(34,34)] := splitPiece (transfer piece857 (by decide) (by decide)) (transfer piece860 (by decide) (by decide))

private theorem piece862 : checked node627 7 (some (0,![(19,29),(0,27),(41,56),(19,49)])) ![(15,33),(14,14),(35,56),(9,56)] := endPiece (transfer piece690 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece863 : checked node661 7 (some (0,![(19,29),(0,27),(41,56),(19,49)])) ![(15,33),(0,33),(35,56),(14,14)] := by decide

private theorem piece864 : checked node671 8 none ![(23,25),(7,19),(49,56),(29,39)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece862 (by decide) (by decide)
  · trivial
  · exact transfer piece863 (by decide) (by decide)

private theorem piece865 : checked node672 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,23),(11,15),(52,56),(34,34)] := midPiece (transfer piece864 (by decide) (by decide))

private theorem piece866 : checked node643 7 (some (0,![(21,29),(3,23),(45,56),(25,43)])) ![(17,33),(14,14),(39,56),(15,53)] := endPiece (transfer piece770 (by decide) (by decide))

private theorem piece867 : checked node644 8 none ![(24,25),(11,15),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece866 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece868 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(24,25),(11,15),(52,56),(34,34)] := endPiece (transfer piece867 (by decide) (by decide))

private theorem piece869 : checked node673 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,25),(11,15),(52,56),(34,34)] := splitPiece (transfer piece865 (by decide) (by decide)) (transfer piece868 (by decide) (by decide))

private theorem piece870 : checked node643 7 (some (0,![(23,33),(3,23),(45,56),(25,43)])) ![(19,37),(14,14),(39,56),(15,53)] := endPiece (transfer piece786 (by decide) (by decide))

private theorem piece871 : checked node644 8 none ![(26,29),(11,15),(52,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece870 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece872 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(26,29),(11,15),(52,56),(34,34)] := endPiece (transfer piece871 (by decide) (by decide))

private theorem piece873 : checked node674 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,15),(52,56),(34,34)] := splitPiece (transfer piece869 (by decide) (by decide)) (transfer piece872 (by decide) (by decide))

private theorem piece874 : checked node675 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,15),(47,56),(34,34)] := splitPiece (transfer piece861 (by decide) (by decide)) (transfer piece873 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece875 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(16,20),(47,56),(34,34)] := by decide

private theorem piece876 : checked node676 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,29),(11,20),(47,56),(34,34)] := splitPiece (transfer piece874 (by decide) (by decide)) (transfer piece875 (by decide) (by decide))

private theorem piece877 : checked node611 7 (some (0,![(27,41),(3,27),(39,56),(25,43)])) ![(23,45),(14,14),(33,56),(15,53)] := endPiece (transfer piece824 (by decide) (by decide))

private theorem piece878 : checked node612 8 none ![(30,38),(11,20),(47,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece877 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece879 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(30,38),(11,20),(47,56),(34,34)] := endPiece (transfer piece878 (by decide) (by decide))

private theorem piece880 : checked node677 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(11,20),(47,56),(34,34)] := splitPiece (transfer piece876 (by decide) (by decide)) (transfer piece879 (by decide) (by decide))

private theorem piece881 : checked node678 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(11,20),(36,56),(34,34)] := splitPiece (transfer piece849 (by decide) (by decide)) (transfer piece880 (by decide) (by decide))

private theorem piece882 : checked node679 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,38),(0,20),(36,56),(34,34)] := splitPiece (transfer piece829 (by decide) (by decide)) (transfer piece881 (by decide) (by decide))

private theorem piece883 : checked node512 5 (some (0,![(19,55),(0,35),(1,56),(0,9)])) ![(32,32),(0,41),(1,56),(0,19)] := endPiece (transfer piece449 (by decide) (by decide))

private theorem piece884 : checked node563 4 (some (0,![(11,55),(25,39),(1,56),(0,29)])) ![(34,34),(19,45),(1,56),(0,39)] := endPiece (transfer piece482 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece885 : checked node310 4 (some (0,![(11,55),(25,39),(1,56),(0,29)])) ![(7,55),(34,34),(1,56),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece886 : checked node681 4 (some (0,![(11,55),(25,39),(1,56),(0,29)])) ![(7,55),(19,45),(34,34),(0,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece887 : checked node14 4 (some (0,![(11,55),(25,39),(1,56),(0,29)])) ![(7,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece888 : checked node682 5 none ![(15,55),(32,32),(1,56),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece884 (by decide) (by decide)
  · exact transfer piece885 (by decide) (by decide)
  · exact transfer piece886 (by decide) (by decide)
  · exact transfer piece887 (by decide) (by decide)

private theorem piece889 : checked node683 5 (some (0,![(19,55),(0,35),(1,56),(0,9)])) ![(15,55),(32,32),(1,56),(0,19)] := endPiece (transfer piece888 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece890 : checked node1 5 (some (0,![(19,55),(0,35),(1,56),(0,9)])) ![(15,55),(0,41),(32,32),(0,19)] := by decide

private theorem piece891 : checked node684 6 none ![(23,55),(1,27),(9,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece883 (by decide) (by decide)
  · exact transfer piece889 (by decide) (by decide)
  · exact transfer piece890 (by decide) (by decide)
  · trivial

private theorem piece892 : checked node685 6 (some (0,![(27,55),(7,21),(15,56),(5,56)])) ![(23,55),(1,27),(9,56),(0,0)] := endPiece (transfer piece891 (by decide) (by decide))

private theorem piece893 : checked node686 7 none ![(31,55),(14,14),(23,56),(15,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece892 (by decide) (by decide)

private theorem piece894 : checked node687 7 (some (0,![(35,55),(0,27),(29,56),(25,43)])) ![(31,55),(14,14),(23,56),(15,53)] := endPiece (transfer piece893 (by decide) (by decide))

private theorem piece895 : checked node688 8 none ![(39,55),(0,20),(36,56),(34,34)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece894 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece896 : checked node689 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(39,55),(0,20),(36,56),(34,34)] := endPiece (transfer piece895 (by decide) (by decide))

private theorem piece897 : checked node690 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(0,20),(36,56),(34,34)] := splitPiece (transfer piece882 (by decide) (by decide)) (transfer piece896 (by decide) (by decide))

private theorem piece898 : checked node691 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(0,20),(15,56),(34,34)] := splitPiece (transfer piece393 (by decide) (by decide)) (transfer piece897 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece899 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(21,41),(15,56),(34,34)] := by decide

private theorem piece900 : checked node692 8 (some (2,![(23,55),(0,39),(17,56),(0,43)])) ![(21,55),(0,41),(15,56),(34,34)] := splitPiece (transfer piece898 (by decide) (by decide)) (transfer piece899 (by decide) (by decide))

private theorem piece901 : checked node693 9 none ![(29,55),(0,27),(29,56),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece345 (by decide) (by decide)
  · exact transfer piece346 (by decide) (by decide)
  · exact transfer piece392 (by decide) (by decide)
  · exact transfer piece900 (by decide) (by decide)

private theorem piece902 : checked node694 9 none ![(1,55),(0,27),(29,56),(0,28)] := splitPiece (transfer piece344 (by decide) (by decide)) (transfer piece901 (by decide) (by decide))

private theorem piece903 : checked node695 9 none ![(1,55),(0,27),(1,56),(0,28)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece902 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece904 : checked node710 8 (some (0,![(1,55),(21,55),(1,56),(0,37)])) ![(32,32),(15,55),(1,56),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece905 : checked node726 7 (some (0,![(1,55),(25,39),(1,56),(0,56)])) ![(34,34),(19,45),(1,56),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece906 : checked node310 7 (some (0,![(1,55),(25,39),(1,56),(0,56)])) ![(1,55),(34,34),(1,56),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece907 : checked node13 7 (some (0,![(1,55),(25,39),(1,56),(0,56)])) ![(1,55),(19,45),(34,34),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece908 : checked node14 7 (some (0,![(1,55),(25,39),(1,56),(0,56)])) ![(1,55),(19,45),(1,56),(34,34)] := by decide

private theorem piece909 : checked node727 8 none ![(1,55),(32,32),(1,56),(0,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece905 (by decide) (by decide)
  · exact transfer piece906 (by decide) (by decide)
  · exact transfer piece907 (by decide) (by decide)
  · exact transfer piece908 (by decide) (by decide)

private theorem piece910 : checked node728 8 (some (0,![(1,55),(21,55),(1,56),(0,37)])) ![(1,55),(32,32),(1,56),(0,47)] := endPiece (transfer piece909 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece911 : checked node730 8 (some (0,![(1,55),(21,55),(1,56),(0,37)])) ![(1,55),(15,55),(32,32),(0,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece912 : checked node14 8 (some (0,![(1,55),(21,55),(1,56),(0,37)])) ![(1,55),(15,55),(1,56),(32,32)] := by decide

private theorem piece913 : checked node731 9 none ![(1,55),(28,55),(1,56),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece904 (by decide) (by decide)
  · exact transfer piece910 (by decide) (by decide)
  · exact transfer piece911 (by decide) (by decide)
  · exact transfer piece912 (by decide) (by decide)

private theorem piece914 : checked node732 9 none ![(1,55),(0,55),(1,56),(0,28)] := splitPiece (transfer piece903 (by decide) (by decide)) (transfer piece913 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece915 : checked node755 8 (some (0,![(1,55),(0,35),(1,35),(19,56)])) ![(24,24),(0,41),(1,41),(9,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece916 : checked node758 8 (some (0,![(1,55),(0,35),(1,35),(19,56)])) ![(1,55),(24,24),(1,41),(9,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece917 : checked node0 7 none ![(22,22),(0,55),(11,37),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece918 : checked node761 7 none ![(22,22),(0,13),(11,24),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece919 : checked node0 7 none ![(22,22),(0,6),(25,37),(29,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece920 : checked node126 7 none ![(22,22),(0,6),(25,31),(36,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece921 : checked node165 6 (some (1,![(21,23),(0,9),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(17,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece922 : checked node14 6 (some (1,![(21,23),(0,9),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(37,56)] := by decide

private theorem piece923 : checked node166 6 (some (1,![(21,23),(0,9),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(17,56)] := splitPiece (transfer piece921 (by decide) (by decide)) (transfer piece922 (by decide) (by decide))

private theorem piece924 : checked node167 7 none ![(22,22),(0,6),(32,37),(36,42)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece923 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece925 : checked node168 7 none ![(22,22),(0,6),(25,37),(36,42)] := splitPiece (transfer piece920 (by decide) (by decide)) (transfer piece924 (by decide) (by decide))

private theorem piece926 : checked node762 7 none ![(22,22),(0,6),(25,37),(29,42)] := splitPiece (transfer piece919 (by decide) (by decide)) (transfer piece925 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece927 : checked node0 7 none ![(22,22),(7,13),(25,37),(29,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece928 : checked node126 7 none ![(22,22),(7,13),(25,31),(36,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece929 : checked node165 6 (some (1,![(21,23),(3,17),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(17,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece930 : checked node14 6 (some (1,![(21,23),(3,17),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(37,56)] := by decide

private theorem piece931 : checked node166 6 (some (1,![(21,23),(3,17),(29,41),(31,47)])) ![(15,29),(14,14),(19,51),(17,56)] := splitPiece (transfer piece929 (by decide) (by decide)) (transfer piece930 (by decide) (by decide))

private theorem piece932 : checked node167 7 none ![(22,22),(7,13),(32,37),(36,42)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece931 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece933 : checked node168 7 none ![(22,22),(7,13),(25,37),(36,42)] := splitPiece (transfer piece928 (by decide) (by decide)) (transfer piece932 (by decide) (by decide))

private theorem piece934 : checked node762 7 none ![(22,22),(7,13),(25,37),(29,42)] := splitPiece (transfer piece927 (by decide) (by decide)) (transfer piece933 (by decide) (by decide))

private theorem piece935 : checked node763 7 none ![(22,22),(0,13),(25,37),(29,42)] := splitPiece (transfer piece926 (by decide) (by decide)) (transfer piece934 (by decide) (by decide))

private theorem piece936 : checked node764 7 none ![(22,22),(0,13),(11,37),(29,42)] := splitPiece (transfer piece918 (by decide) (by decide)) (transfer piece935 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece937 : checked node140 7 none ![(22,22),(0,13),(11,37),(43,56)] := by decide

private theorem piece938 : checked node765 7 none ![(22,22),(0,13),(11,37),(29,56)] := splitPiece (transfer piece936 (by decide) (by decide)) (transfer piece937 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece939 : checked node7 7 none ![(22,22),(14,27),(11,37),(29,56)] := by decide

private theorem piece940 : checked node766 7 none ![(22,22),(0,27),(11,37),(29,56)] := splitPiece (transfer piece938 (by decide) (by decide)) (transfer piece939 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece941 : checked node7 7 none ![(22,22),(28,55),(11,37),(29,56)] := by decide

private theorem piece942 : checked node767 7 none ![(22,22),(0,55),(11,37),(29,56)] := splitPiece (transfer piece940 (by decide) (by decide)) (transfer piece941 (by decide) (by decide))

private theorem piece943 : checked node768 7 none ![(22,22),(0,55),(11,37),(0,56)] := splitPiece (transfer piece917 (by decide) (by decide)) (transfer piece942 (by decide) (by decide))

private theorem piece944 : checked node769 7 (some (0,![(1,55),(0,49),(17,31),(0,56)])) ![(22,22),(0,55),(11,37),(0,56)] := endPiece (transfer piece943 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece945 : checked node13 7 (some (0,![(1,55),(0,49),(17,31),(0,56)])) ![(1,55),(22,22),(11,37),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece946 : checked node0 6 none ![(36,36),(0,55),(9,35),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece947 : checked node72 6 none ![(36,36),(0,13),(9,22),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece948 : checked node89 6 none ![(36,36),(0,6),(23,35),(29,42)] := by decide

set_option maxHeartbeats 0 in
private theorem piece949 : checked node89 6 none ![(36,36),(7,13),(23,35),(29,42)] := by decide

private theorem piece950 : checked node90 6 none ![(36,36),(0,13),(23,35),(29,42)] := splitPiece (transfer piece948 (by decide) (by decide)) (transfer piece949 (by decide) (by decide))

private theorem piece951 : checked node91 6 none ![(36,36),(0,13),(9,35),(29,42)] := splitPiece (transfer piece947 (by decide) (by decide)) (transfer piece950 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece952 : checked node107 6 none ![(36,36),(0,13),(9,35),(43,56)] := by decide

private theorem piece953 : checked node108 6 none ![(36,36),(0,13),(9,35),(29,56)] := splitPiece (transfer piece951 (by decide) (by decide)) (transfer piece952 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece954 : checked node7 6 none ![(36,36),(14,27),(9,35),(29,56)] := by decide

private theorem piece955 : checked node109 6 none ![(36,36),(0,27),(9,35),(29,56)] := splitPiece (transfer piece953 (by decide) (by decide)) (transfer piece954 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece956 : checked node7 6 none ![(36,36),(28,55),(9,35),(29,56)] := by decide

private theorem piece957 : checked node110 6 none ![(36,36),(0,55),(9,35),(29,56)] := splitPiece (transfer piece955 (by decide) (by decide)) (transfer piece956 (by decide) (by decide))

private theorem piece958 : checked node111 6 none ![(36,36),(0,55),(9,35),(0,56)] := splitPiece (transfer piece946 (by decide) (by decide)) (transfer piece957 (by decide) (by decide))

private theorem piece959 : checked node112 6 (some (0,![(1,55),(0,55),(15,29),(0,56)])) ![(36,36),(0,55),(9,35),(0,56)] := endPiece (transfer piece958 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece960 : checked node13 6 (some (0,![(1,55),(0,55),(15,29),(0,56)])) ![(1,55),(36,36),(9,35),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece961 : checked node1 6 (some (0,![(1,55),(0,55),(15,29),(0,56)])) ![(1,55),(0,55),(9,35),(36,36)] := by decide

private theorem piece962 : checked node178 7 none ![(1,55),(0,55),(22,22),(0,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece959 (by decide) (by decide)
  · exact transfer piece960 (by decide) (by decide)
  · trivial
  · exact transfer piece961 (by decide) (by decide)

private theorem piece963 : checked node179 7 (some (0,![(1,55),(0,49),(17,31),(0,56)])) ![(1,55),(0,55),(22,22),(0,56)] := endPiece (transfer piece962 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece964 : checked node1 7 (some (0,![(1,55),(0,49),(17,31),(0,56)])) ![(1,55),(0,55),(11,37),(22,22)] := by decide

private theorem piece965 : checked node770 8 none ![(1,55),(0,41),(24,24),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece944 (by decide) (by decide)
  · exact transfer piece945 (by decide) (by decide)
  · exact transfer piece963 (by decide) (by decide)
  · exact transfer piece964 (by decide) (by decide)

private theorem piece966 : checked node771 8 (some (0,![(1,55),(0,35),(1,35),(19,56)])) ![(1,55),(0,41),(24,24),(9,56)] := endPiece (transfer piece965 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece967 : checked node1 8 (some (0,![(1,55),(0,35),(1,35),(19,56)])) ![(1,55),(0,41),(1,41),(24,24)] := by decide

private theorem piece968 : checked node772 9 none ![(1,55),(0,27),(1,28),(29,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece915 (by decide) (by decide)
  · exact transfer piece916 (by decide) (by decide)
  · exact transfer piece966 (by decide) (by decide)
  · exact transfer piece967 (by decide) (by decide)

private theorem piece969 : checked node55 8 none ![(22,22),(0,41),(15,56),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece44 (by decide) (by decide)

private theorem piece970 : checked node56 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(22,22),(0,41),(15,56),(9,56)] := endPiece (transfer piece969 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece971 : checked node67 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(22,22),(15,56),(9,56)] := by decide

private theorem piece972 : checked node115 8 none ![(1,35),(0,41),(22,22),(9,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece61 (by decide) (by decide)
  · exact transfer piece62 (by decide) (by decide)
  · trivial
  · exact transfer piece63 (by decide) (by decide)

private theorem piece973 : checked node116 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(0,41),(22,22),(9,56)] := endPiece (transfer piece972 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece974 : checked node117 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(0,20),(15,35),(22,22)] := by decide

private theorem piece975 : checked node187 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,18),(0,20),(36,56),(22,22)] := endPiece (transfer piece132 (by decide) (by decide))

private theorem piece976 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,27),(0,10),(36,46),(22,22)] := endPiece (transfer piece166 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece977 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(36,41),(22,22)] := by decide

private theorem piece978 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(0,5),(42,46),(22,22)] := endPiece (transfer piece194 (by decide) (by decide))

private theorem piece979 : checked node238 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(0,5),(42,46),(22,22)] := midPiece (transfer piece209 (by decide) (by decide))

private theorem piece980 : checked node239 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(42,46),(22,22)] := splitPiece (transfer piece978 (by decide) (by decide)) (transfer piece979 (by decide) (by decide))

private theorem piece981 : checked node240 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(36,46),(22,22)] := splitPiece (transfer piece977 (by decide) (by decide)) (transfer piece980 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece982 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(36,41),(22,22)] := by decide

private theorem piece983 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(6,10),(42,46),(22,22)] := endPiece (transfer piece222 (by decide) (by decide))

private theorem piece984 : checked node246 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(6,10),(42,46),(22,22)] := midPiece (transfer piece233 (by decide) (by decide))

private theorem piece985 : checked node247 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(42,46),(22,22)] := splitPiece (transfer piece983 (by decide) (by decide)) (transfer piece984 (by decide) (by decide))

private theorem piece986 : checked node248 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(36,46),(22,22)] := splitPiece (transfer piece982 (by decide) (by decide)) (transfer piece985 (by decide) (by decide))

private theorem piece987 : checked node249 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,10),(36,46),(22,22)] := splitPiece (transfer piece981 (by decide) (by decide)) (transfer piece986 (by decide) (by decide))

private theorem piece988 : checked node250 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(0,10),(36,46),(22,22)] := splitPiece (transfer piece976 (by decide) (by decide)) (transfer piece987 (by decide) (by decide))

private theorem piece989 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,27),(0,10),(47,56),(22,22)] := endPiece (transfer piece240 (by decide) (by decide))

private theorem piece990 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(0,5),(47,51),(22,22)] := endPiece (transfer piece243 (by decide) (by decide))

private theorem piece991 : checked node253 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(0,5),(47,51),(22,22)] := midPiece (transfer piece247 (by decide) (by decide))

private theorem piece992 : checked node254 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(47,51),(22,22)] := splitPiece (transfer piece990 (by decide) (by decide)) (transfer piece991 (by decide) (by decide))

private theorem piece993 : checked node230 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(0,5),(52,56),(22,22)] := endPiece (transfer piece251 (by decide) (by decide))

private theorem piece994 : checked node253 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(0,5),(52,56),(22,22)] := midPiece (transfer piece255 (by decide) (by decide))

private theorem piece995 : checked node254 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(52,56),(22,22)] := splitPiece (transfer piece993 (by decide) (by decide)) (transfer piece994 (by decide) (by decide))

private theorem piece996 : checked node255 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,5),(47,56),(22,22)] := splitPiece (transfer piece992 (by decide) (by decide)) (transfer piece995 (by decide) (by decide))

private theorem piece997 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(6,10),(47,51),(22,22)] := endPiece (transfer piece260 (by decide) (by decide))

private theorem piece998 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(6,10),(47,51),(22,22)] := midPiece (transfer piece264 (by decide) (by decide))

private theorem piece999 : checked node258 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(47,51),(22,22)] := splitPiece (transfer piece997 (by decide) (by decide)) (transfer piece998 (by decide) (by decide))

private theorem piece1000 : checked node214 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(6,10),(52,56),(22,22)] := endPiece (transfer piece268 (by decide) (by decide))

private theorem piece1001 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(6,10),(52,56),(22,22)] := midPiece (transfer piece272 (by decide) (by decide))

private theorem piece1002 : checked node258 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(52,56),(22,22)] := splitPiece (transfer piece1000 (by decide) (by decide)) (transfer piece1001 (by decide) (by decide))

private theorem piece1003 : checked node259 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(6,10),(47,56),(22,22)] := splitPiece (transfer piece999 (by decide) (by decide)) (transfer piece1002 (by decide) (by decide))

private theorem piece1004 : checked node260 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(0,10),(47,56),(22,22)] := splitPiece (transfer piece996 (by decide) (by decide)) (transfer piece1003 (by decide) (by decide))

private theorem piece1005 : checked node261 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(0,10),(47,56),(22,22)] := splitPiece (transfer piece989 (by decide) (by decide)) (transfer piece1004 (by decide) (by decide))

private theorem piece1006 : checked node262 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(0,10),(36,56),(22,22)] := splitPiece (transfer piece988 (by decide) (by decide)) (transfer piece1005 (by decide) (by decide))

private theorem piece1007 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,27),(11,20),(36,46),(22,22)] := endPiece (transfer piece287 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1008 : checked node1 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,20),(36,41),(22,22)] := by decide

private theorem piece1009 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(11,15),(42,46),(22,22)] := endPiece (transfer piece298 (by decide) (by decide))

private theorem piece1010 : checked node246 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(11,15),(42,46),(22,22)] := midPiece (transfer piece308 (by decide) (by decide))

private theorem piece1011 : checked node265 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,15),(42,46),(22,22)] := splitPiece (transfer piece1009 (by decide) (by decide)) (transfer piece1010 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1012 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(16,20),(42,46),(22,22)] := by decide

private theorem piece1013 : checked node266 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,20),(42,46),(22,22)] := splitPiece (transfer piece1011 (by decide) (by decide)) (transfer piece1012 (by decide) (by decide))

private theorem piece1014 : checked node267 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,20),(36,46),(22,22)] := splitPiece (transfer piece1008 (by decide) (by decide)) (transfer piece1013 (by decide) (by decide))

private theorem piece1015 : checked node268 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(11,20),(36,46),(22,22)] := splitPiece (transfer piece1007 (by decide) (by decide)) (transfer piece1014 (by decide) (by decide))

private theorem piece1016 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,27),(11,20),(47,56),(22,22)] := endPiece (transfer piece316 (by decide) (by decide))

private theorem piece1017 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(11,15),(47,51),(22,22)] := endPiece (transfer piece319 (by decide) (by decide))

private theorem piece1018 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(11,15),(47,51),(22,22)] := midPiece (transfer piece323 (by decide) (by decide))

private theorem piece1019 : checked node269 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,15),(47,51),(22,22)] := splitPiece (transfer piece1017 (by decide) (by decide)) (transfer piece1018 (by decide) (by decide))

private theorem piece1020 : checked node264 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,31),(11,15),(52,56),(22,22)] := endPiece (transfer piece327 (by decide) (by decide))

private theorem piece1021 : checked node257 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(32,35),(11,15),(52,56),(22,22)] := midPiece (transfer piece331 (by decide) (by decide))

private theorem piece1022 : checked node269 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,15),(52,56),(22,22)] := splitPiece (transfer piece1020 (by decide) (by decide)) (transfer piece1021 (by decide) (by decide))

private theorem piece1023 : checked node270 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,15),(47,56),(22,22)] := splitPiece (transfer piece1019 (by decide) (by decide)) (transfer piece1022 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1024 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(16,20),(47,56),(22,22)] := by decide

private theorem piece1025 : checked node271 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(28,35),(11,20),(47,56),(22,22)] := splitPiece (transfer piece1023 (by decide) (by decide)) (transfer piece1024 (by decide) (by decide))

private theorem piece1026 : checked node272 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(11,20),(47,56),(22,22)] := splitPiece (transfer piece1016 (by decide) (by decide)) (transfer piece1025 (by decide) (by decide))

private theorem piece1027 : checked node273 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(11,20),(36,56),(22,22)] := splitPiece (transfer piece1015 (by decide) (by decide)) (transfer piece1026 (by decide) (by decide))

private theorem piece1028 : checked node274 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(19,35),(0,20),(36,56),(22,22)] := splitPiece (transfer piece1006 (by decide) (by decide)) (transfer piece1027 (by decide) (by decide))

private theorem piece1029 : checked node275 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(0,20),(36,56),(22,22)] := splitPiece (transfer piece975 (by decide) (by decide)) (transfer piece1028 (by decide) (by decide))

private theorem piece1030 : checked node276 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(0,20),(15,56),(22,22)] := splitPiece (transfer piece974 (by decide) (by decide)) (transfer piece1029 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1031 : checked node14 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(21,41),(15,56),(22,22)] := by decide

private theorem piece1032 : checked node277 8 (some (2,![(1,33),(0,39),(17,56),(13,56)])) ![(1,35),(0,41),(15,56),(22,22)] := splitPiece (transfer piece1030 (by decide) (by decide)) (transfer piece1031 (by decide) (by decide))

private theorem piece1033 : checked node278 9 none ![(1,28),(0,27),(29,56),(29,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece970 (by decide) (by decide)
  · exact transfer piece971 (by decide) (by decide)
  · exact transfer piece973 (by decide) (by decide)
  · exact transfer piece1032 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece1034 : checked node285 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(34,34),(0,41),(15,56),(9,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1035 : checked node310 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(34,34),(15,56),(9,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1036 : checked node312 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,35),(14,14),(17,34),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1037 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,35),(14,14),(35,51),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1038 : checked node328 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,25),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1039 : checked node332 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,20),(14,14),(44,47),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1040 : checked node336 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,20),(14,14),(48,51),(15,21)] := by decide

private theorem piece1041 : checked node337 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,20),(14,14),(44,51),(15,21)] := splitPiece (transfer piece1039 (by decide) (by decide)) (transfer piece1040 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1042 : checked node346 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(21,25),(14,14),(44,51),(15,21)] := by decide

private theorem piece1043 : checked node347 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,25),(14,14),(44,51),(15,21)] := splitPiece (transfer piece1041 (by decide) (by decide)) (transfer piece1042 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1044 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,25),(14,14),(44,51),(22,28)] := by decide

private theorem piece1045 : checked node348 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,25),(14,14),(44,51),(15,28)] := splitPiece (transfer piece1043 (by decide) (by decide)) (transfer piece1044 (by decide) (by decide))

private theorem piece1046 : checked node349 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,25),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1038 (by decide) (by decide)) (transfer piece1045 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1047 : checked node361 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,35),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1048 : checked node368 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,30),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1049 : checked node375 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(31,35),(14,14),(44,51),(15,21)] := by decide

private theorem piece1050 : checked node376 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,35),(14,14),(44,51),(15,21)] := splitPiece (transfer piece1048 (by decide) (by decide)) (transfer piece1049 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1051 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,35),(14,14),(44,51),(22,28)] := by decide

private theorem piece1052 : checked node377 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,35),(14,14),(44,51),(15,28)] := splitPiece (transfer piece1050 (by decide) (by decide)) (transfer piece1051 (by decide) (by decide))

private theorem piece1053 : checked node378 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(26,35),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1047 (by decide) (by decide)) (transfer piece1052 (by decide) (by decide))

private theorem piece1054 : checked node379 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,35),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1046 (by decide) (by decide)) (transfer piece1053 (by decide) (by decide))

private theorem piece1055 : checked node380 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,35),(14,14),(35,51),(0,28)] := splitPiece (transfer piece1037 (by decide) (by decide)) (transfer piece1054 (by decide) (by decide))

private theorem piece1056 : checked node381 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,35),(14,14),(17,51),(0,28)] := splitPiece (transfer piece1036 (by decide) (by decide)) (transfer piece1055 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1057 : checked node1 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,55),(14,14),(17,34),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1058 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,55),(14,14),(35,51),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1059 : checked node393 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,45),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1060 : checked node400 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,40),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1061 : checked node407 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(41,45),(14,14),(44,51),(15,21)] := by decide

private theorem piece1062 : checked node408 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,45),(14,14),(44,51),(15,21)] := splitPiece (transfer piece1060 (by decide) (by decide)) (transfer piece1061 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1063 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,45),(14,14),(44,51),(22,28)] := by decide

private theorem piece1064 : checked node409 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,45),(14,14),(44,51),(15,28)] := splitPiece (transfer piece1062 (by decide) (by decide)) (transfer piece1063 (by decide) (by decide))

private theorem piece1065 : checked node410 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,45),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1059 (by decide) (by decide)) (transfer piece1064 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1066 : checked node422 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,55),(14,14),(35,43),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1067 : checked node429 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,50),(14,14),(44,51),(15,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1068 : checked node436 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(51,55),(14,14),(44,51),(15,21)] := by decide

private theorem piece1069 : checked node437 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,55),(14,14),(44,51),(15,21)] := splitPiece (transfer piece1067 (by decide) (by decide)) (transfer piece1068 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1070 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,55),(14,14),(44,51),(22,28)] := by decide

private theorem piece1071 : checked node438 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,55),(14,14),(44,51),(15,28)] := splitPiece (transfer piece1069 (by decide) (by decide)) (transfer piece1070 (by decide) (by decide))

private theorem piece1072 : checked node439 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(46,55),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1066 (by decide) (by decide)) (transfer piece1071 (by decide) (by decide))

private theorem piece1073 : checked node440 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,55),(14,14),(35,51),(15,28)] := splitPiece (transfer piece1065 (by decide) (by decide)) (transfer piece1072 (by decide) (by decide))

private theorem piece1074 : checked node441 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,55),(14,14),(35,51),(0,28)] := splitPiece (transfer piece1058 (by decide) (by decide)) (transfer piece1073 (by decide) (by decide))

private theorem piece1075 : checked node442 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(36,55),(14,14),(17,51),(0,28)] := splitPiece (transfer piece1057 (by decide) (by decide)) (transfer piece1074 (by decide) (by decide))

private theorem piece1076 : checked node443 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,55),(14,14),(17,51),(0,28)] := splitPiece (transfer piece1056 (by decide) (by decide)) (transfer piece1075 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1077 : checked node14 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,55),(14,14),(17,51),(29,56)] := by decide

private theorem piece1078 : checked node444 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,55),(14,14),(17,51),(0,56)] := splitPiece (transfer piece1076 (by decide) (by decide)) (transfer piece1077 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1079 : checked node73 7 (some (1,![(21,55),(0,43),(27,41),(7,56)])) ![(15,55),(0,53),(17,51),(14,14)] := by decide

private theorem piece1080 : checked node445 8 none ![(23,55),(0,39),(31,37),(13,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1078 (by decide) (by decide)
  · trivial
  · exact transfer piece1079 (by decide) (by decide)

private theorem piece1081 : checked node446 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(0,41),(34,34),(9,56)] := midPiece (transfer piece1080 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1082 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(0,20),(15,35),(34,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1083 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(36,41),(34,34)] := by decide

private theorem piece1084 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(0,2),(42,46),(34,34)] := midPiece (transfer piece495 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1085 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(0,2),(42,46),(34,34)] := by decide

private theorem piece1086 : checked node577 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,2),(42,46),(34,34)] := splitPiece (transfer piece1084 (by decide) (by decide)) (transfer piece1085 (by decide) (by decide))

private theorem piece1087 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(3,5),(42,46),(34,34)] := midPiece (transfer piece501 (by decide) (by decide))

private theorem piece1088 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(3,5),(42,46),(34,34)] := endPiece (transfer piece510 (by decide) (by decide))

private theorem piece1089 : checked node580 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(3,5),(42,46),(34,34)] := splitPiece (transfer piece1087 (by decide) (by decide)) (transfer piece1088 (by decide) (by decide))

private theorem piece1090 : checked node581 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,5),(42,46),(34,34)] := splitPiece (transfer piece1086 (by decide) (by decide)) (transfer piece1089 (by decide) (by decide))

private theorem piece1091 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(0,5),(42,46),(34,34)] := endPiece (transfer piece526 (by decide) (by decide))

private theorem piece1092 : checked node582 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(42,46),(34,34)] := splitPiece (transfer piece1090 (by decide) (by decide)) (transfer piece1091 (by decide) (by decide))

private theorem piece1093 : checked node583 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(36,46),(34,34)] := splitPiece (transfer piece1083 (by decide) (by decide)) (transfer piece1092 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1094 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(36,41),(34,34)] := by decide

private theorem piece1095 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(6,10),(42,46),(34,34)] := midPiece (transfer piece533 (by decide) (by decide))

private theorem piece1096 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(6,10),(42,46),(34,34)] := endPiece (transfer piece536 (by decide) (by decide))

private theorem piece1097 : checked node580 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(6,10),(42,46),(34,34)] := splitPiece (transfer piece1095 (by decide) (by decide)) (transfer piece1096 (by decide) (by decide))

private theorem piece1098 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(6,10),(42,46),(34,34)] := endPiece (transfer piece540 (by decide) (by decide))

private theorem piece1099 : checked node584 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(42,46),(34,34)] := splitPiece (transfer piece1097 (by decide) (by decide)) (transfer piece1098 (by decide) (by decide))

private theorem piece1100 : checked node585 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(36,46),(34,34)] := splitPiece (transfer piece1094 (by decide) (by decide)) (transfer piece1099 (by decide) (by decide))

private theorem piece1101 : checked node586 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,10),(36,46),(34,34)] := splitPiece (transfer piece1093 (by decide) (by decide)) (transfer piece1100 (by decide) (by decide))

private theorem piece1102 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(30,38),(0,10),(36,46),(34,34)] := endPiece (transfer piece557 (by decide) (by decide))

private theorem piece1103 : checked node587 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(0,10),(36,46),(34,34)] := splitPiece (transfer piece1101 (by decide) (by decide)) (transfer piece1102 (by decide) (by decide))

private theorem piece1104 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(0,2),(47,51),(34,34)] := midPiece (transfer piece568 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1105 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(0,2),(47,51),(34,34)] := by decide

private theorem piece1106 : checked node577 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,2),(47,51),(34,34)] := splitPiece (transfer piece1104 (by decide) (by decide)) (transfer piece1105 (by decide) (by decide))

private theorem piece1107 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(3,5),(47,51),(34,34)] := midPiece (transfer piece574 (by decide) (by decide))

private theorem piece1108 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(3,5),(47,51),(34,34)] := endPiece (transfer piece647 (by decide) (by decide))

private theorem piece1109 : checked node614 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(3,5),(47,51),(34,34)] := splitPiece (transfer piece1107 (by decide) (by decide)) (transfer piece1108 (by decide) (by decide))

private theorem piece1110 : checked node615 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,5),(47,51),(34,34)] := splitPiece (transfer piece1106 (by decide) (by decide)) (transfer piece1109 (by decide) (by decide))

private theorem piece1111 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(0,5),(47,51),(34,34)] := endPiece (transfer piece659 (by decide) (by decide))

private theorem piece1112 : checked node616 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(47,51),(34,34)] := splitPiece (transfer piece1110 (by decide) (by decide)) (transfer piece1111 (by decide) (by decide))

private theorem piece1113 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(0,2),(52,56),(34,34)] := midPiece (transfer piece693 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1114 : checked node576 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(0,2),(52,56),(34,34)] := by decide

private theorem piece1115 : checked node630 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,2),(52,56),(34,34)] := splitPiece (transfer piece1113 (by decide) (by decide)) (transfer piece1114 (by decide) (by decide))

private theorem piece1116 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(3,5),(52,56),(34,34)] := midPiece (transfer piece699 (by decide) (by decide))

private theorem piece1117 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(3,5),(52,56),(34,34)] := endPiece (transfer piece772 (by decide) (by decide))

private theorem piece1118 : checked node646 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(3,5),(52,56),(34,34)] := splitPiece (transfer piece1116 (by decide) (by decide)) (transfer piece1117 (by decide) (by decide))

private theorem piece1119 : checked node647 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(0,5),(52,56),(34,34)] := splitPiece (transfer piece1115 (by decide) (by decide)) (transfer piece1118 (by decide) (by decide))

private theorem piece1120 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(0,5),(52,56),(34,34)] := endPiece (transfer piece788 (by decide) (by decide))

private theorem piece1121 : checked node648 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(52,56),(34,34)] := splitPiece (transfer piece1119 (by decide) (by decide)) (transfer piece1120 (by decide) (by decide))

private theorem piece1122 : checked node649 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,5),(47,56),(34,34)] := splitPiece (transfer piece1112 (by decide) (by decide)) (transfer piece1121 (by decide) (by decide))

private theorem piece1123 : checked node574 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(6,10),(47,51),(34,34)] := midPiece (transfer piece794 (by decide) (by decide))

private theorem piece1124 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(6,10),(47,51),(34,34)] := endPiece (transfer piece797 (by decide) (by decide))

private theorem piece1125 : checked node614 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(6,10),(47,51),(34,34)] := splitPiece (transfer piece1123 (by decide) (by decide)) (transfer piece1124 (by decide) (by decide))

private theorem piece1126 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(6,10),(47,51),(34,34)] := endPiece (transfer piece801 (by decide) (by decide))

private theorem piece1127 : checked node650 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(47,51),(34,34)] := splitPiece (transfer piece1125 (by decide) (by decide)) (transfer piece1126 (by decide) (by decide))

private theorem piece1128 : checked node629 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(6,10),(52,56),(34,34)] := midPiece (transfer piece806 (by decide) (by decide))

private theorem piece1129 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(6,10),(52,56),(34,34)] := endPiece (transfer piece809 (by decide) (by decide))

private theorem piece1130 : checked node646 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(6,10),(52,56),(34,34)] := splitPiece (transfer piece1128 (by decide) (by decide)) (transfer piece1129 (by decide) (by decide))

private theorem piece1131 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(6,10),(52,56),(34,34)] := endPiece (transfer piece813 (by decide) (by decide))

private theorem piece1132 : checked node651 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(52,56),(34,34)] := splitPiece (transfer piece1130 (by decide) (by decide)) (transfer piece1131 (by decide) (by decide))

private theorem piece1133 : checked node652 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(6,10),(47,56),(34,34)] := splitPiece (transfer piece1127 (by decide) (by decide)) (transfer piece1132 (by decide) (by decide))

private theorem piece1134 : checked node653 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(0,10),(47,56),(34,34)] := splitPiece (transfer piece1122 (by decide) (by decide)) (transfer piece1133 (by decide) (by decide))

private theorem piece1135 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(30,38),(0,10),(47,56),(34,34)] := endPiece (transfer piece826 (by decide) (by decide))

private theorem piece1136 : checked node654 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(0,10),(47,56),(34,34)] := splitPiece (transfer piece1134 (by decide) (by decide)) (transfer piece1135 (by decide) (by decide))

private theorem piece1137 : checked node655 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(0,10),(36,56),(34,34)] := splitPiece (transfer piece1103 (by decide) (by decide)) (transfer piece1136 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1138 : checked node1 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,20),(36,41),(34,34)] := by decide

private theorem piece1139 : checked node663 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(11,15),(42,46),(34,34)] := midPiece (transfer piece833 (by decide) (by decide))

private theorem piece1140 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(11,15),(42,46),(34,34)] := endPiece (transfer piece836 (by decide) (by decide))

private theorem piece1141 : checked node664 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(11,15),(42,46),(34,34)] := splitPiece (transfer piece1139 (by decide) (by decide)) (transfer piece1140 (by decide) (by decide))

private theorem piece1142 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(11,15),(42,46),(34,34)] := endPiece (transfer piece840 (by decide) (by decide))

private theorem piece1143 : checked node665 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,15),(42,46),(34,34)] := splitPiece (transfer piece1141 (by decide) (by decide)) (transfer piece1142 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1144 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(16,20),(42,46),(34,34)] := by decide

private theorem piece1145 : checked node666 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,20),(42,46),(34,34)] := splitPiece (transfer piece1143 (by decide) (by decide)) (transfer piece1144 (by decide) (by decide))

private theorem piece1146 : checked node667 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,20),(36,46),(34,34)] := splitPiece (transfer piece1138 (by decide) (by decide)) (transfer piece1145 (by decide) (by decide))

private theorem piece1147 : checked node579 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(30,38),(11,20),(36,46),(34,34)] := endPiece (transfer piece847 (by decide) (by decide))

private theorem piece1148 : checked node668 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(11,20),(36,46),(34,34)] := splitPiece (transfer piece1146 (by decide) (by decide)) (transfer piece1147 (by decide) (by decide))

private theorem piece1149 : checked node663 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(11,15),(47,51),(34,34)] := midPiece (transfer piece852 (by decide) (by decide))

private theorem piece1150 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(11,15),(47,51),(34,34)] := endPiece (transfer piece855 (by decide) (by decide))

private theorem piece1151 : checked node669 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(11,15),(47,51),(34,34)] := splitPiece (transfer piece1149 (by decide) (by decide)) (transfer piece1150 (by decide) (by decide))

private theorem piece1152 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(11,15),(47,51),(34,34)] := endPiece (transfer piece859 (by decide) (by decide))

private theorem piece1153 : checked node670 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,15),(47,51),(34,34)] := splitPiece (transfer piece1151 (by decide) (by decide)) (transfer piece1152 (by decide) (by decide))

private theorem piece1154 : checked node672 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,23),(11,15),(52,56),(34,34)] := midPiece (transfer piece864 (by decide) (by decide))

private theorem piece1155 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(24,25),(11,15),(52,56),(34,34)] := endPiece (transfer piece867 (by decide) (by decide))

private theorem piece1156 : checked node673 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,25),(11,15),(52,56),(34,34)] := splitPiece (transfer piece1154 (by decide) (by decide)) (transfer piece1155 (by decide) (by decide))

private theorem piece1157 : checked node645 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(26,29),(11,15),(52,56),(34,34)] := endPiece (transfer piece871 (by decide) (by decide))

private theorem piece1158 : checked node674 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,15),(52,56),(34,34)] := splitPiece (transfer piece1156 (by decide) (by decide)) (transfer piece1157 (by decide) (by decide))

private theorem piece1159 : checked node675 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,15),(47,56),(34,34)] := splitPiece (transfer piece1153 (by decide) (by decide)) (transfer piece1158 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1160 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(16,20),(47,56),(34,34)] := by decide

private theorem piece1161 : checked node676 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,29),(11,20),(47,56),(34,34)] := splitPiece (transfer piece1159 (by decide) (by decide)) (transfer piece1160 (by decide) (by decide))

private theorem piece1162 : checked node613 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(30,38),(11,20),(47,56),(34,34)] := endPiece (transfer piece878 (by decide) (by decide))

private theorem piece1163 : checked node677 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(11,20),(47,56),(34,34)] := splitPiece (transfer piece1161 (by decide) (by decide)) (transfer piece1162 (by decide) (by decide))

private theorem piece1164 : checked node678 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(11,20),(36,56),(34,34)] := splitPiece (transfer piece1148 (by decide) (by decide)) (transfer piece1163 (by decide) (by decide))

private theorem piece1165 : checked node679 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,38),(0,20),(36,56),(34,34)] := splitPiece (transfer piece1137 (by decide) (by decide)) (transfer piece1164 (by decide) (by decide))

private theorem piece1166 : checked node689 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(39,55),(0,20),(36,56),(34,34)] := endPiece (transfer piece895 (by decide) (by decide))

private theorem piece1167 : checked node690 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(0,20),(36,56),(34,34)] := splitPiece (transfer piece1165 (by decide) (by decide)) (transfer piece1166 (by decide) (by decide))

private theorem piece1168 : checked node691 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(0,20),(15,56),(34,34)] := splitPiece (transfer piece1082 (by decide) (by decide)) (transfer piece1167 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1169 : checked node14 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(21,41),(15,56),(34,34)] := by decide

private theorem piece1170 : checked node692 8 (some (2,![(23,55),(0,39),(17,56),(13,56)])) ![(21,55),(0,41),(15,56),(34,34)] := splitPiece (transfer piece1168 (by decide) (by decide)) (transfer piece1169 (by decide) (by decide))

private theorem piece1171 : checked node693 9 none ![(29,55),(0,27),(29,56),(29,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1034 (by decide) (by decide)
  · exact transfer piece1035 (by decide) (by decide)
  · exact transfer piece1081 (by decide) (by decide)
  · exact transfer piece1170 (by decide) (by decide)

private theorem piece1172 : checked node694 9 none ![(1,55),(0,27),(29,56),(29,56)] := splitPiece (transfer piece1033 (by decide) (by decide)) (transfer piece1171 (by decide) (by decide))

private theorem piece1173 : checked node773 9 none ![(1,55),(0,27),(1,56),(29,56)] := splitPiece (transfer piece968 (by decide) (by decide)) (transfer piece1172 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece1174 : checked node7 9 none ![(1,55),(28,55),(1,56),(29,56)] := by decide

private theorem piece1175 : checked node774 9 none ![(1,55),(0,55),(1,56),(29,56)] := splitPiece (transfer piece1173 (by decide) (by decide)) (transfer piece1174 (by decide) (by decide))

private theorem piece1176 : checked node775 9 none ![(1,55),(0,55),(1,56),(0,56)] := splitPiece (transfer piece914 (by decide) (by decide)) (transfer piece1175 (by decide) (by decide))

private theorem dead : checked node775 9 none (cap) := transfer piece1176 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 29), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 3) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 28),
    0 < lo g j i c → pos r (MetricCell.clip 28 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 3) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 28),
    hi g j i c < 56 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 28 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![16,28,28,40] : Fin 4 → ℝ) i) : 2*L ≤ 112*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<28) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node775 9 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1,cost2,cost3] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(7/2:ℝ)*a ∨ U<(2/1:ℝ)*c ∨ U<(7/5:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/112) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric28

end Patrolling
