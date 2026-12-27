import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric25

private def cap : CenteredBox 4 := ![(1,49),(0,49),(1,50),(0,50)]

def pos (i : Fin 1) (j : Fin 26) : ℕ :=
  (#[#[0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[16,24,24,36]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50],
    #[17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,12,12,18]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,6,6,9]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,18,18,27]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 51) : ℕ :=
  (#[#[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,50,50,50,50,50,50,50,50,50,50,50,50,50,50]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 2 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1],![cost0,cost2,cost3]]

private def lo : Fin 2 → Fin 3 → Fin 4 → MetricCell 25 → ℕ := ![![lo0,lo1,lo1],![lo0,lo2,lo3]]

private def hi : Fin 2 → Fin 3 → Fin 4 → MetricCell 25 → ℕ := ![![hi0,hi1,hi1],![hi0,hi2,hi3]]

private def angle (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 2 → ℝ := ![1/2,1/4]

private def node0 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 19 ![.empty, .empty, node1, .empty]

private def node3 : MidTree 4 := .midState node2

private def node4 : MidTree 4 := .askAt 1 0 ![.empty, .empty, .empty, node3]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, .empty]

private def node7 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node8 : MidTree 4 := .split 3 25 node6 node7

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 16 ![.empty, node9, .empty, node1]

private def node11 : MidTree 4 := .midState node10

private def node12 : MidTree 4 := .split 3 25 node0 node7

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .endState node7

private def node15 : MidTree 4 := .ask 19 ![.empty, .empty, node13, node14]

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .ask 13 ![.empty, node16, node13, node14]

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .split 3 23 node0 node7

private def node20 : MidTree 4 := .endState node19

private def node21 : MidTree 4 := .ask 9 ![node18, .empty, node20, node14]

private def node22 : MidTree 4 := .endState node21

private def node23 : MidTree 4 := .ask 18 ![.empty, node22, node1, .empty]

private def node24 : MidTree 4 := .endState node23

private def node25 : MidTree 4 := .ask 6 ![.empty, node5, node11, node24]

private def node26 : MidTree 4 := .endState node25

private def node27 : MidTree 4 := .split 3 22 node0 node7

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .ask 9 ![node18, .empty, node28, node14]

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .ask 19 ![.empty, node30, node1, .empty]

private def node32 : MidTree 4 := .midState node31

private def node33 : MidTree 4 := .split 3 17 node0 node7

private def node34 : MidTree 4 := .midState node7

private def node35 : MidTree 4 := .split 3 31 node1 node34

private def node36 : MidTree 4 := .split 1 16 node35 node14

private def node37 : MidTree 4 := .split 0 28 node36 node36

private def node38 : MidTree 4 := .split 3 26 node1 node37

private def node39 : MidTree 4 := .split 1 23 node38 node14

private def node40 : MidTree 4 := .split 3 17 node1 node39

private def node41 : MidTree 4 := .askAt 1 19 ![.empty, .empty, node40, .empty]

private def node42 : MidTree 4 := .split 1 20 node4 node41

private def node43 : MidTree 4 := .split 3 8 node2 node42

private def node44 : MidTree 4 := .ask 9 ![node18, .empty, node13, node14]

private def node45 : MidTree 4 := .endState node44

private def node46 : MidTree 4 := .endState node33

private def node47 : MidTree 4 := .ask 18 ![.empty, node45, node46, .empty]

private def node48 : MidTree 4 := .split 1 26 node43 node47

private def node49 : MidTree 4 := .split 2 38 node0 node48

private def node50 : MidTree 4 := .split 3 17 node49 node7

private def node51 : MidTree 4 := .split 2 25 node33 node50

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .split 3 19 node0 node7

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .ask 9 ![.empty, .empty, node54, node14]

private def node56 : MidTree 4 := .midState node55

private def node57 : MidTree 4 := .ask 19 ![.empty, node56, node1, .empty]

private def node58 : MidTree 4 := .split 1 8 node35 node35

private def node59 : MidTree 4 := .split 0 26 node58 node58

private def node60 : MidTree 4 := .split 3 33 node59 node34

private def node61 : MidTree 4 := .split 1 12 node60 node14

private def node62 : MidTree 4 := .split 0 34 node35 node35

private def node63 : MidTree 4 := .split 1 8 node62 node62

private def node64 : MidTree 4 := .split 3 33 node63 node34

private def node65 : MidTree 4 := .split 1 12 node64 node14

private def node66 : MidTree 4 := .split 0 30 node61 node65

private def node67 : MidTree 4 := .split 3 28 node1 node66

private def node68 : MidTree 4 := .split 1 19 node67 node14

private def node69 : MidTree 4 := .split 3 18 node1 node68

private def node70 : MidTree 4 := .askAt 1 19 ![.empty, .empty, node69, .empty]

private def node71 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, node14]

private def node72 : MidTree 4 := .midState node71

private def node73 : MidTree 4 := .split 3 28 node1 node34

private def node74 : MidTree 4 := .split 1 25 node73 node14

private def node75 : MidTree 4 := .split 3 18 node1 node74

private def node76 : MidTree 4 := .ask 19 ![.empty, node72, node75, .empty]

private def node77 : MidTree 4 := .split 1 22 node70 node76

private def node78 : MidTree 4 := .split 3 19 node77 node7

private def node79 : MidTree 4 := .split 3 21 node0 node7

private def node80 : MidTree 4 := .endState node79

private def node81 : MidTree 4 := .ask 19 ![.empty, node72, node80, node14]

private def node82 : MidTree 4 := .split 1 28 node78 node81

private def node83 : MidTree 4 := .split 2 38 node0 node82

private def node84 : MidTree 4 := .split 3 12 node57 node83

private def node85 : MidTree 4 := .split 2 25 node0 node84

private def node86 : MidTree 4 := .split 3 25 node85 node7

private def node87 : MidTree 4 := .endState node86

private def node88 : MidTree 4 := .split 3 20 node0 node7

private def node89 : MidTree 4 := .endState node88

private def node90 : MidTree 4 := .ask 19 ![.empty, .empty, node89, node14]

private def node91 : MidTree 4 := .endState node90

private def node92 : MidTree 4 := .ask 13 ![.empty, node91, .empty, .empty]

private def node93 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node94 : MidTree 4 := .endState node93

private def node95 : MidTree 4 := .ask 18 ![.empty, .empty, node94, .empty]

private def node96 : MidTree 4 := .ask 19 ![.empty, .empty, node20, node14]

private def node97 : MidTree 4 := .endState node96

private def node98 : MidTree 4 := .ask 13 ![.empty, node97, .empty, node14]

private def node99 : MidTree 4 := .split 1 24 node95 node98

private def node100 : MidTree 4 := .split 3 6 node92 node99

private def node101 : MidTree 4 := .split 1 30 node100 node98

private def node102 : MidTree 4 := .split 2 38 node0 node101

private def node103 : MidTree 4 := .split 1 21 node73 node14

private def node104 : MidTree 4 := .split 3 18 node1 node103

private def node105 : MidTree 4 := .ask 19 ![.empty, .empty, node104, .empty]

private def node106 : MidTree 4 := .ask 13 ![.empty, node16, .empty, node14]

private def node107 : MidTree 4 := .split 1 24 node105 node106

private def node108 : MidTree 4 := .split 3 19 node107 node7

private def node109 : MidTree 4 := .split 1 30 node108 node106

private def node110 : MidTree 4 := .split 2 38 node0 node109

private def node111 : MidTree 4 := .split 3 12 node102 node110

private def node112 : MidTree 4 := .split 2 25 node0 node111

private def node113 : MidTree 4 := .split 3 25 node112 node7

private def node114 : MidTree 4 := .endState node113

private def node115 : MidTree 4 := .ask 9 ![node114, .empty, node13, node14]

private def node116 : MidTree 4 := .endState node115

private def node117 : MidTree 4 := .ask 15 ![node87, node116, node13, node14]

private def node118 : MidTree 4 := .endState node117

private def node119 : MidTree 4 := .split 0 25 node33 node33

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .ask 14 ![node52, node118, node120, node14]

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .ask 13 ![node32, node122, node1, .empty]

private def node124 : MidTree 4 := .endState node123

private def node125 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node124]

private def node126 : MidTree 4 := .endState node125

private def node127 : MidTree 4 := .ask 6 ![.empty, node13, .empty, node1]

private def node128 : MidTree 4 := .endState node127

private def node129 : MidTree 4 := .ask 12 ![.empty, .empty, node128, node94]

private def node130 : MidTree 4 := .ask 12 ![.empty, .empty, node128, node1]

private def node131 : MidTree 4 := .midState node0

private def node132 : MidTree 4 := .split 3 19 node131 node14

private def node133 : MidTree 4 := .split 2 36 node94 node132

private def node134 : MidTree 4 := .split 0 32 node133 node133

private def node135 : MidTree 4 := .split 3 23 node134 node14

private def node136 : MidTree 4 := .split 2 29 node1 node135

private def node137 : MidTree 4 := .split 3 32 node136 node14

private def node138 : MidTree 4 := .ask 6 ![.empty, node137, .empty, .empty]

private def node139 : MidTree 4 := .split 2 26 node130 node138

private def node140 : MidTree 4 := .split 3 32 node0 node139

private def node141 : MidTree 4 := .split 1 6 node140 node140

private def node142 : MidTree 4 := .split 2 20 node129 node141

private def node143 : MidTree 4 := .split 3 26 node0 node7

private def node144 : MidTree 4 := .endState node143

private def node145 : MidTree 4 := .ask 6 ![.empty, node144, .empty, node1]

private def node146 : MidTree 4 := .endState node145

private def node147 : MidTree 4 := .ask 12 ![.empty, .empty, node146, node94]

private def node148 : MidTree 4 := .ask 12 ![.empty, .empty, node146, node1]

private def node149 : MidTree 4 := .ask 6 ![.empty, node14, .empty, .empty]

private def node150 : MidTree 4 := .split 2 26 node148 node149

private def node151 : MidTree 4 := .split 3 29 node0 node7

private def node152 : MidTree 4 := .endState node151

private def node153 : MidTree 4 := .ask 6 ![.empty, node152, .empty, node1]

private def node154 : MidTree 4 := .endState node153

private def node155 : MidTree 4 := .ask 12 ![.empty, .empty, node154, .empty]

private def node156 : MidTree 4 := .split 3 44 node150 node155

private def node157 : MidTree 4 := .split 1 6 node156 node156

private def node158 : MidTree 4 := .split 2 20 node147 node157

private def node159 : MidTree 4 := .split 3 38 node142 node158

private def node160 : MidTree 4 := .split 1 12 node159 node7

private def node161 : MidTree 4 := .split 1 24 node160 node7

private def node162 : MidTree 4 := .split 3 25 node0 node161

private def node163 : MidTree 4 := .endState node162

private def node164 : MidTree 4 := .ask 16 ![node163, node13, .empty, node1]

private def node165 : MidTree 4 := .endState node164

private def node166 : MidTree 4 := .split 3 25 node93 node7

private def node167 : MidTree 4 := .endState node166

private def node168 : MidTree 4 := .endState node6

private def node169 : MidTree 4 := .midState node93

private def node170 : MidTree 4 := .split 3 19 node169 node14

private def node171 : MidTree 4 := .split 2 35 node94 node170

private def node172 : MidTree 4 := .split 0 24 node171 node171

private def node173 : MidTree 4 := .split 3 12 node169 node172

private def node174 : MidTree 4 := .split 2 28 node168 node173

private def node175 : MidTree 4 := .split 3 25 node174 node14

private def node176 : MidTree 4 := .ask 6 ![.empty, node175, .empty, node131]

private def node177 : MidTree 4 := .midState node176

private def node178 : MidTree 4 := .ask 16 ![.empty, node167, node177, node1]

private def node179 : MidTree 4 := .endState node178

private def node180 : MidTree 4 := .split 3 27 node0 node7

private def node181 : MidTree 4 := .endState node180

private def node182 : MidTree 4 := .ask 12 ![node179, node181, .empty, node1]

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 6 ![.empty, node14, node183, .empty]

private def node185 : MidTree 4 := .midState node184

private def node186 : MidTree 4 := .split 3 32 node0 node7

private def node187 : MidTree 4 := .endState node186

private def node188 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, .empty]

private def node189 : MidTree 4 := .split 3 25 node188 node7

private def node190 : MidTree 4 := .endState node189

private def node191 : MidTree 4 := .ask 12 ![node179, node190, .empty, node94]

private def node192 : MidTree 4 := .endState node191

private def node193 : MidTree 4 := .ask 6 ![.empty, node187, node192, .empty]

private def node194 : MidTree 4 := .endState node188

private def node195 : MidTree 4 := .split 2 34 node194 node170

private def node196 : MidTree 4 := .split 0 22 node195 node195

private def node197 : MidTree 4 := .split 3 23 node196 node14

private def node198 : MidTree 4 := .split 2 27 node1 node197

private def node199 : MidTree 4 := .split 3 32 node198 node14

private def node200 : MidTree 4 := .ask 6 ![.empty, node199, .empty, .empty]

private def node201 : MidTree 4 := .midState node149

private def node202 : MidTree 4 := .askAt 1 25 ![.empty, .empty, .empty, node201]

private def node203 : MidTree 4 := .split 2 30 node200 node202

private def node204 : MidTree 4 := .split 1 6 node203 node203

private def node205 : MidTree 4 := .split 3 41 node204 node149

private def node206 : MidTree 4 := .split 2 24 node193 node205

private def node207 : MidTree 4 := .split 1 12 node206 node7

private def node208 : MidTree 4 := .split 3 32 node0 node207

private def node209 : MidTree 4 := .split 1 24 node208 node186

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .split 0 25 node186 node186

private def node212 : MidTree 4 := .endState node211

private def node213 : MidTree 4 := .split 3 29 node93 node7

private def node214 : MidTree 4 := .endState node213

private def node215 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, node1]

private def node216 : MidTree 4 := .midState node215

private def node217 : MidTree 4 := .ask 6 ![.empty, node214, node216, node194]

private def node218 : MidTree 4 := .split 2 32 node168 node170

private def node219 : MidTree 4 := .split 0 20 node218 node218

private def node220 : MidTree 4 := .split 3 23 node219 node14

private def node221 : MidTree 4 := .split 2 25 node1 node220

private def node222 : MidTree 4 := .split 3 32 node221 node14

private def node223 : MidTree 4 := .ask 6 ![.empty, node222, node216, .empty]

private def node224 : MidTree 4 := .split 3 17 node131 node14

private def node225 : MidTree 4 := .split 2 42 node224 node224

private def node226 : MidTree 4 := .split 0 16 node225 node225

private def node227 : MidTree 4 := .split 3 19 node226 node14

private def node228 : MidTree 4 := .split 2 38 node1 node227

private def node229 : MidTree 4 := .split 0 24 node225 node225

private def node230 : MidTree 4 := .split 3 19 node229 node14

private def node231 : MidTree 4 := .split 2 38 node1 node230

private def node232 : MidTree 4 := .split 0 20 node228 node231

private def node233 : MidTree 4 := .split 3 23 node232 node14

private def node234 : MidTree 4 := .split 2 31 node1 node233

private def node235 : MidTree 4 := .split 3 32 node234 node14

private def node236 : MidTree 4 := .askAt 1 6 ![.empty, node235, .empty, .empty]

private def node237 : MidTree 4 := .split 2 28 node223 node236

private def node238 : MidTree 4 := .split 3 32 node0 node237

private def node239 : MidTree 4 := .split 1 6 node238 node238

private def node240 : MidTree 4 := .split 2 22 node217 node239

private def node241 : MidTree 4 := .ask 6 ![.empty, node14, node216, .empty]

private def node242 : MidTree 4 := .split 3 38 node240 node241

private def node243 : MidTree 4 := .split 1 12 node242 node7

private def node244 : MidTree 4 := .split 1 24 node243 node7

private def node245 : MidTree 4 := .split 3 25 node0 node244

private def node246 : MidTree 4 := .endState node245

private def node247 : MidTree 4 := .ask 10 ![node246, node13, node165, node1]

private def node248 : MidTree 4 := .endState node247

private def node249 : MidTree 4 := .ask 11 ![node210, node212, node248, node1]

private def node250 : MidTree 4 := .endState node249

private def node251 : MidTree 4 := .ask 12 ![node185, node14, node250, .empty]

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, node252]

private def node254 : MidTree 4 := .endState node253

private def node255 : MidTree 4 := .ask 19 ![.empty, .empty, node254, .empty]

private def node256 : MidTree 4 := .endState node202

private def node257 : MidTree 4 := .ask 12 ![node179, node144, .empty, node1]

private def node258 : MidTree 4 := .endState node257

private def node259 : MidTree 4 := .ask 6 ![.empty, node14, node258, .empty]

private def node260 : MidTree 4 := .endState node259

private def node261 : MidTree 4 := .ask 19 ![.empty, .empty, node256, node260]

private def node262 : MidTree 4 := .endState node261

private def node263 : MidTree 4 := .ask 6 ![.empty, node126, .empty, .empty]

private def node264 : MidTree 4 := .endState node263

private def node265 : MidTree 4 := .ask 15 ![node262, .empty, node169, node264]

private def node266 : MidTree 4 := .split 0 28 node255 node265

private def node267 : MidTree 4 := .split 1 3 node266 node266

private def node268 : MidTree 4 := .ask 15 ![node262, .empty, .empty, node264]

private def node269 : MidTree 4 := .split 0 28 node255 node268

private def node270 : MidTree 4 := .split 1 3 node269 node269

private def node271 : MidTree 4 := .split 2 44 node267 node270

private def node272 : MidTree 4 := .ask 15 ![node262, .empty, node131, node264]

private def node273 : MidTree 4 := .split 0 31 node271 node272

private def node274 : MidTree 4 := .split 2 44 node266 node269

private def node275 : MidTree 4 := .split 0 31 node274 node272

private def node276 : MidTree 4 := .split 1 6 node273 node275

private def node277 : MidTree 4 := .ask 15 ![.empty, .empty, node131, node264]

private def node278 : MidTree 4 := .split 0 37 node276 node277

private def node279 : MidTree 4 := .split 2 38 node0 node278

private def node280 : MidTree 4 := .split 1 12 node279 node7

private def node281 : MidTree 4 := .split 0 25 node255 node280

private def node282 : MidTree 4 := .split 2 25 node0 node281

private def node283 : MidTree 4 := .split 1 24 node282 node7

private def node284 : MidTree 4 := .endState node283

private def node285 : MidTree 4 := .ask 10 ![node26, node126, node165, node284]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 25 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 25)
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
private theorem piece0 : checked node26 10 (some (0,![(1,49),(0,49),(1,50),(0,50)])) ![(20,20),(0,49),(1,50),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node32 8 (some (0,![(1,49),(3,37),(1,50),(0,9)])) ![(26,26),(0,43),(1,50),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node52 7 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(28,28),(15,37),(1,50),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node0 6 none ![(30,30),(17,39),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node57 6 none ![(30,30),(17,39),(26,50),(0,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node0 6 none ![(30,30),(17,39),(26,38),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node82 6 none ![(30,30),(17,39),(39,50),(13,25)] := by decide

private theorem piece7 : checked node83 6 none ![(30,30),(17,39),(26,50),(13,25)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

private theorem piece8 : checked node84 6 none ![(30,30),(17,39),(26,50),(0,25)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

private theorem piece9 : checked node85 6 none ![(30,30),(17,39),(1,50),(0,25)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece10 : checked node7 6 none ![(30,30),(17,39),(1,50),(26,50)] := by decide

private theorem piece11 : checked node86 6 none ![(30,30),(17,39),(1,50),(0,50)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node87 6 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(30,30),(17,39),(1,50),(0,50)] := endPiece (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node116 6 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(30,30),(1,50),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node13 6 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(17,39),(30,30),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node14 6 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(17,39),(1,50),(30,30)] := by decide

private theorem piece16 : checked node117 7 none ![(1,49),(28,28),(1,50),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece12 (by decide) (by decide)
  · exact transfer piece13 (by decide) (by decide)
  · exact transfer piece14 (by decide) (by decide)
  · exact transfer piece15 (by decide) (by decide)

private theorem piece17 : checked node118 7 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(28,28),(1,50),(0,35)] := endPiece (transfer piece16 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece18 : checked node120 7 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(28,28),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node14 7 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(1,50),(28,28)] := by decide

private theorem piece20 : checked node121 8 none ![(1,49),(26,26),(1,50),(0,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece17 (by decide) (by decide)
  · exact transfer piece18 (by decide) (by decide)
  · exact transfer piece19 (by decide) (by decide)

private theorem piece21 : checked node122 8 (some (0,![(1,49),(3,37),(1,50),(0,9)])) ![(1,49),(26,26),(1,50),(0,17)] := endPiece (transfer piece20 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece22 : checked node1 8 (some (0,![(1,49),(3,37),(1,50),(0,9)])) ![(1,49),(0,43),(26,26),(0,17)] := by decide

private theorem piece23 : checked node123 9 none ![(1,49),(9,31),(1,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece21 (by decide) (by decide)
  · exact transfer piece22 (by decide) (by decide)
  · trivial

private theorem piece24 : checked node124 9 (some (0,![(1,49),(15,25),(1,50),(0,50)])) ![(1,49),(9,31),(1,50),(0,0)] := endPiece (transfer piece23 (by decide) (by decide))

private theorem piece25 : checked node125 10 none ![(1,49),(20,20),(1,50),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece24 (by decide) (by decide)

private theorem piece26 : checked node126 10 (some (0,![(1,49),(0,49),(1,50),(0,50)])) ![(1,49),(20,20),(1,50),(0,50)] := endPiece (transfer piece25 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece27 : checked node0 9 none ![(32,32),(0,49),(9,31),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece28 : checked node142 9 none ![(32,32),(0,12),(9,31),(26,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node158 9 none ![(32,32),(0,12),(9,31),(39,50)] := by decide

private theorem piece30 : checked node159 9 none ![(32,32),(0,12),(9,31),(26,50)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node7 9 none ![(32,32),(13,24),(9,31),(26,50)] := by decide

private theorem piece32 : checked node160 9 none ![(32,32),(0,24),(9,31),(26,50)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node7 9 none ![(32,32),(25,49),(9,31),(26,50)] := by decide

private theorem piece34 : checked node161 9 none ![(32,32),(0,49),(9,31),(26,50)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node162 9 none ![(32,32),(0,49),(9,31),(0,50)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

private theorem piece36 : checked node163 9 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(32,32),(0,49),(9,31),(0,50)] := endPiece (transfer piece35 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece37 : checked node13 9 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(1,49),(32,32),(9,31),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node1 9 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(1,49),(0,49),(9,31),(32,32)] := by decide

private theorem piece39 : checked node164 10 none ![(1,49),(0,49),(20,20),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece36 (by decide) (by decide)
  · exact transfer piece37 (by decide) (by decide)
  · trivial
  · exact transfer piece38 (by decide) (by decide)

private theorem piece40 : checked node165 10 (some (0,![(1,49),(0,49),(1,50),(0,50)])) ![(1,49),(0,49),(20,20),(0,50)] := endPiece (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node0 10 none ![(1,49),(0,24),(1,25),(20,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece42 : checked node185 7 (some (0,![(1,45),(0,49),(21,50),(41,50)])) ![(24,24),(0,49),(15,50),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece43 : checked node14 7 (some (0,![(1,45),(0,49),(21,50),(41,50)])) ![(1,49),(24,24),(15,50),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece44 : checked node0 6 none ![(22,22),(0,24),(13,35),(15,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece45 : checked node193 6 none ![(22,22),(0,12),(13,24),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece46 : checked node205 6 none ![(22,22),(0,12),(25,35),(33,50)] := by decide

private theorem piece47 : checked node206 6 none ![(22,22),(0,12),(13,35),(33,50)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece48 : checked node7 6 none ![(22,22),(13,24),(13,35),(33,50)] := by decide

private theorem piece49 : checked node207 6 none ![(22,22),(0,24),(13,35),(33,50)] := splitPiece (transfer piece47 (by decide) (by decide)) (transfer piece48 (by decide) (by decide))

private theorem piece50 : checked node208 6 none ![(22,22),(0,24),(13,35),(15,50)] := splitPiece (transfer piece44 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node186 6 none ![(22,22),(25,49),(13,35),(15,50)] := by decide

private theorem piece52 : checked node209 6 none ![(22,22),(0,49),(13,35),(15,50)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node210 6 (some (0,![(1,49),(0,49),(19,29),(23,50)])) ![(22,22),(0,49),(13,35),(15,50)] := endPiece (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node212 6 (some (0,![(1,49),(0,49),(19,29),(23,50)])) ![(1,49),(22,22),(13,35),(15,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node0 5 none ![(20,20),(0,49),(11,33),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece56 : checked node217 5 none ![(20,20),(0,12),(11,22),(26,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece57 : checked node0 5 none ![(20,20),(0,6),(23,33),(26,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece58 : checked node223 5 none ![(20,20),(0,6),(23,28),(33,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece59 : checked node236 5 none ![(20,20),(0,6),(29,33),(33,38)] := by decide

private theorem piece60 : checked node237 5 none ![(20,20),(0,6),(23,33),(33,38)] := splitPiece (transfer piece58 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

private theorem piece61 : checked node238 5 none ![(20,20),(0,6),(23,33),(26,38)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece62 : checked node0 5 none ![(20,20),(7,12),(23,33),(26,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node223 5 none ![(20,20),(7,12),(23,28),(33,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node236 5 none ![(20,20),(7,12),(29,33),(33,38)] := by decide

private theorem piece65 : checked node237 5 none ![(20,20),(7,12),(23,33),(33,38)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece64 (by decide) (by decide))

private theorem piece66 : checked node238 5 none ![(20,20),(7,12),(23,33),(26,38)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node239 5 none ![(20,20),(0,12),(23,33),(26,38)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node240 5 none ![(20,20),(0,12),(11,33),(26,38)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node241 5 none ![(20,20),(0,12),(11,33),(39,50)] := by decide

private theorem piece70 : checked node242 5 none ![(20,20),(0,12),(11,33),(26,50)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece71 : checked node7 5 none ![(20,20),(13,24),(11,33),(26,50)] := by decide

private theorem piece72 : checked node243 5 none ![(20,20),(0,24),(11,33),(26,50)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece73 : checked node7 5 none ![(20,20),(25,49),(11,33),(26,50)] := by decide

private theorem piece74 : checked node244 5 none ![(20,20),(0,49),(11,33),(26,50)] := splitPiece (transfer piece72 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

private theorem piece75 : checked node245 5 none ![(20,20),(0,49),(11,33),(0,50)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece74 (by decide) (by decide))

private theorem piece76 : checked node246 5 (some (0,![(1,49),(0,49),(17,27),(5,50)])) ![(20,20),(0,49),(11,33),(0,50)] := endPiece (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node13 5 (some (0,![(1,49),(0,49),(17,27),(5,50)])) ![(1,49),(20,20),(11,33),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece78 : checked node0 4 none ![(32,32),(0,49),(9,31),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece79 : checked node142 4 none ![(32,32),(0,12),(9,31),(26,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node158 4 none ![(32,32),(0,12),(9,31),(39,50)] := by decide

private theorem piece81 : checked node159 4 none ![(32,32),(0,12),(9,31),(26,50)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node7 4 none ![(32,32),(13,24),(9,31),(26,50)] := by decide

private theorem piece83 : checked node160 4 none ![(32,32),(0,24),(9,31),(26,50)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece84 : checked node7 4 none ![(32,32),(25,49),(9,31),(26,50)] := by decide

private theorem piece85 : checked node161 4 none ![(32,32),(0,49),(9,31),(26,50)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node162 4 none ![(32,32),(0,49),(9,31),(0,50)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

private theorem piece87 : checked node163 4 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(32,32),(0,49),(9,31),(0,50)] := endPiece (transfer piece86 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece88 : checked node13 4 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(1,49),(32,32),(9,31),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece89 : checked node1 4 (some (0,![(1,49),(0,49),(15,25),(0,50)])) ![(1,49),(0,49),(9,31),(32,32)] := by decide

private theorem piece90 : checked node164 5 none ![(1,49),(0,49),(20,20),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece87 (by decide) (by decide)
  · exact transfer piece88 (by decide) (by decide)
  · trivial
  · exact transfer piece89 (by decide) (by decide)

private theorem piece91 : checked node165 5 (some (0,![(1,49),(0,49),(17,27),(5,50)])) ![(1,49),(0,49),(20,20),(0,50)] := endPiece (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node1 5 (some (0,![(1,49),(0,49),(17,27),(5,50)])) ![(1,49),(0,49),(11,33),(20,20)] := by decide

private theorem piece93 : checked node247 6 none ![(1,49),(0,49),(22,22),(15,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece76 (by decide) (by decide)
  · exact transfer piece77 (by decide) (by decide)
  · exact transfer piece91 (by decide) (by decide)
  · exact transfer piece92 (by decide) (by decide)

private theorem piece94 : checked node248 6 (some (0,![(1,49),(0,49),(19,29),(23,50)])) ![(1,49),(0,49),(22,22),(15,50)] := endPiece (transfer piece93 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece95 : checked node1 6 (some (0,![(1,49),(0,49),(19,29),(23,50)])) ![(1,49),(0,49),(13,35),(22,22)] := by decide

private theorem piece96 : checked node249 7 none ![(1,49),(0,49),(24,24),(33,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece53 (by decide) (by decide)
  · exact transfer piece54 (by decide) (by decide)
  · exact transfer piece94 (by decide) (by decide)
  · exact transfer piece95 (by decide) (by decide)

private theorem piece97 : checked node250 7 (some (0,![(1,45),(0,49),(21,50),(41,50)])) ![(1,49),(0,49),(24,24),(33,50)] := endPiece (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node251 8 none ![(1,41),(0,47),(27,49),(50,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece42 (by decide) (by decide)
  · exact transfer piece43 (by decide) (by decide)
  · exact transfer piece97 (by decide) (by decide)
  · trivial

private theorem piece99 : checked node252 8 (some (0,![(1,37),(0,41),(33,43),(0,47)])) ![(1,41),(0,47),(27,49),(50,50)] := endPiece (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node253 9 none ![(1,33),(0,35),(38,38),(3,37)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece99 (by decide) (by decide)

private theorem piece101 : checked node254 9 (some (0,![(1,29),(0,29),(21,50),(11,29)])) ![(1,33),(0,35),(38,38),(3,37)] := endPiece (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node255 10 none ![(1,25),(0,24),(26,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece101 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece103 : checked node0 10 none ![(26,49),(0,12),(26,38),(20,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece104 : checked node185 7 (some (0,![(7,47),(0,33),(21,50),(41,50)])) ![(24,24),(0,39),(15,50),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece105 : checked node14 7 (some (0,![(7,47),(0,33),(21,50),(41,50)])) ![(3,49),(24,24),(15,50),(33,50)] := by decide

private theorem piece106 : checked node210 6 (some (0,![(1,49),(0,45),(19,29),(23,50)])) ![(22,22),(0,49),(13,35),(15,50)] := endPiece (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece107 : checked node212 6 (some (0,![(1,49),(0,45),(19,29),(23,50)])) ![(1,49),(22,22),(13,35),(15,50)] := by decide

private theorem piece108 : checked node248 6 (some (0,![(1,49),(0,45),(19,29),(23,50)])) ![(1,49),(0,49),(22,22),(15,50)] := endPiece (transfer piece93 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece109 : checked node1 6 (some (0,![(1,49),(0,45),(19,29),(23,50)])) ![(1,49),(0,49),(13,35),(22,22)] := by decide

private theorem piece110 : checked node249 7 none ![(3,49),(0,39),(24,24),(33,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece106 (by decide) (by decide)
  · exact transfer piece107 (by decide) (by decide)
  · exact transfer piece108 (by decide) (by decide)
  · exact transfer piece109 (by decide) (by decide)

private theorem piece111 : checked node250 7 (some (0,![(7,47),(0,33),(21,50),(41,50)])) ![(3,49),(0,39),(24,24),(33,50)] := endPiece (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node251 8 none ![(11,43),(0,27),(27,49),(50,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece104 (by decide) (by decide)
  · exact transfer piece105 (by decide) (by decide)
  · exact transfer piece111 (by decide) (by decide)
  · trivial

private theorem piece113 : checked node252 8 (some (0,![(15,39),(0,21),(33,43),(0,47)])) ![(11,43),(0,27),(27,49),(50,50)] := endPiece (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node253 9 none ![(19,35),(0,15),(38,38),(3,37)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece113 (by decide) (by decide)

private theorem piece115 : checked node254 9 (some (0,![(23,31),(0,9),(33,49),(11,29)])) ![(19,35),(0,15),(38,38),(3,37)] := endPiece (transfer piece114 (by decide) (by decide))

private theorem piece116 : checked node255 10 none ![(26,28),(0,3),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece115 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece117 : checked node262 9 (some (0,![(25,35),(0,9),(33,49),(11,29)])) ![(30,30),(0,15),(27,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece118 : checked node169 9 (some (0,![(25,35),(0,9),(33,49),(11,29)])) ![(21,39),(0,15),(30,30),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece119 : checked node32 6 (some (0,![(1,49),(0,29),(1,50),(0,9)])) ![(26,26),(0,35),(1,50),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece120 : checked node52 5 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(28,28),(15,37),(1,50),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece121 : checked node0 4 none ![(30,30),(17,39),(1,25),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece122 : checked node57 4 none ![(30,30),(17,39),(26,50),(0,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece123 : checked node0 4 none ![(30,30),(17,39),(26,38),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece124 : checked node82 4 none ![(30,30),(17,39),(39,50),(13,25)] := by decide

private theorem piece125 : checked node83 4 none ![(30,30),(17,39),(26,50),(13,25)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

private theorem piece126 : checked node84 4 none ![(30,30),(17,39),(26,50),(0,25)] := splitPiece (transfer piece122 (by decide) (by decide)) (transfer piece125 (by decide) (by decide))

private theorem piece127 : checked node85 4 none ![(30,30),(17,39),(1,50),(0,25)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece126 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece128 : checked node7 4 none ![(30,30),(17,39),(1,50),(26,50)] := by decide

private theorem piece129 : checked node86 4 none ![(30,30),(17,39),(1,50),(0,50)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece128 (by decide) (by decide))

private theorem piece130 : checked node87 4 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(30,30),(17,39),(1,50),(0,50)] := endPiece (transfer piece129 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece131 : checked node116 4 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(30,30),(1,50),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece132 : checked node13 4 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(17,39),(30,30),(0,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece133 : checked node14 4 (some (0,![(1,49),(23,33),(1,50),(0,45)])) ![(1,49),(17,39),(1,50),(30,30)] := by decide

private theorem piece134 : checked node117 5 none ![(1,49),(28,28),(1,50),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece130 (by decide) (by decide)
  · exact transfer piece131 (by decide) (by decide)
  · exact transfer piece132 (by decide) (by decide)
  · exact transfer piece133 (by decide) (by decide)

private theorem piece135 : checked node118 5 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(28,28),(1,50),(0,35)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece136 : checked node120 5 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(28,28),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece137 : checked node14 5 (some (0,![(1,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(1,50),(28,28)] := by decide

private theorem piece138 : checked node121 6 none ![(1,49),(26,26),(1,50),(0,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece120 (by decide) (by decide)
  · exact transfer piece135 (by decide) (by decide)
  · exact transfer piece136 (by decide) (by decide)
  · exact transfer piece137 (by decide) (by decide)

private theorem piece139 : checked node122 6 (some (0,![(1,49),(0,29),(1,50),(0,9)])) ![(1,49),(26,26),(1,50),(0,17)] := endPiece (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece140 : checked node1 6 (some (0,![(1,49),(0,29),(1,50),(0,9)])) ![(1,49),(0,35),(26,26),(0,17)] := by decide

private theorem piece141 : checked node123 7 none ![(5,49),(1,23),(3,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece119 (by decide) (by decide)
  · exact transfer piece139 (by decide) (by decide)
  · exact transfer piece140 (by decide) (by decide)
  · trivial

private theorem piece142 : checked node124 7 (some (0,![(9,49),(7,17),(9,50),(3,50)])) ![(5,49),(1,23),(3,50),(0,0)] := endPiece (transfer piece141 (by decide) (by decide))

private theorem piece143 : checked node125 8 none ![(13,47),(12,12),(15,50),(13,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece142 (by decide) (by decide)

private theorem piece144 : checked node126 8 (some (0,![(17,43),(0,21),(21,50),(21,39)])) ![(13,47),(12,12),(15,50),(13,47)] := endPiece (transfer piece143 (by decide) (by decide))

private theorem piece145 : checked node263 9 none ![(21,39),(0,15),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece144 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece146 : checked node264 9 (some (0,![(25,35),(0,9),(33,49),(11,29)])) ![(21,39),(0,15),(27,50),(30,30)] := endPiece (transfer piece145 (by decide) (by decide))

private theorem piece147 : checked node265 10 none ![(29,31),(0,3),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece117 (by decide) (by decide)
  · trivial
  · exact transfer piece118 (by decide) (by decide)
  · exact transfer piece146 (by decide) (by decide)

private theorem piece148 : checked node266 10 none ![(26,31),(0,3),(39,44),(20,20)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece149 : checked node185 7 (some (0,![(7,47),(0,35),(21,50),(41,50)])) ![(24,24),(0,41),(15,50),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece150 : checked node14 7 (some (0,![(7,47),(0,35),(21,50),(41,50)])) ![(3,49),(24,24),(15,50),(33,50)] := by decide

private theorem piece151 : checked node210 6 (some (0,![(1,49),(0,47),(19,29),(23,50)])) ![(22,22),(0,49),(13,35),(15,50)] := endPiece (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece152 : checked node212 6 (some (0,![(1,49),(0,47),(19,29),(23,50)])) ![(1,49),(22,22),(13,35),(15,50)] := by decide

private theorem piece153 : checked node248 6 (some (0,![(1,49),(0,47),(19,29),(23,50)])) ![(1,49),(0,49),(22,22),(15,50)] := endPiece (transfer piece93 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece154 : checked node1 6 (some (0,![(1,49),(0,47),(19,29),(23,50)])) ![(1,49),(0,49),(13,35),(22,22)] := by decide

private theorem piece155 : checked node249 7 none ![(3,49),(0,41),(24,24),(33,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece151 (by decide) (by decide)
  · exact transfer piece152 (by decide) (by decide)
  · exact transfer piece153 (by decide) (by decide)
  · exact transfer piece154 (by decide) (by decide)

private theorem piece156 : checked node250 7 (some (0,![(7,47),(0,35),(21,50),(41,50)])) ![(3,49),(0,41),(24,24),(33,50)] := endPiece (transfer piece155 (by decide) (by decide))

private theorem piece157 : checked node251 8 none ![(11,43),(0,29),(27,49),(50,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece149 (by decide) (by decide)
  · exact transfer piece150 (by decide) (by decide)
  · exact transfer piece156 (by decide) (by decide)
  · trivial

private theorem piece158 : checked node252 8 (some (0,![(15,39),(0,23),(33,43),(0,47)])) ![(11,43),(0,29),(27,49),(50,50)] := endPiece (transfer piece157 (by decide) (by decide))

private theorem piece159 : checked node253 9 none ![(19,35),(0,17),(38,38),(3,37)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece158 (by decide) (by decide)

private theorem piece160 : checked node254 9 (some (0,![(23,31),(0,11),(33,49),(11,29)])) ![(19,35),(0,17),(38,38),(3,37)] := endPiece (transfer piece159 (by decide) (by decide))

private theorem piece161 : checked node255 10 none ![(26,28),(4,6),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece160 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece162 : checked node262 9 (some (0,![(25,35),(0,11),(33,49),(11,29)])) ![(30,30),(0,17),(27,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece163 : checked node169 9 (some (0,![(25,35),(0,11),(33,49),(11,29)])) ![(21,39),(0,17),(30,30),(3,37)] := by decide

private theorem piece164 : checked node126 8 (some (0,![(17,43),(0,23),(21,50),(21,39)])) ![(13,47),(12,12),(15,50),(13,47)] := endPiece (transfer piece143 (by decide) (by decide))

private theorem piece165 : checked node263 9 none ![(21,39),(0,17),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece164 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece166 : checked node264 9 (some (0,![(25,35),(0,11),(33,49),(11,29)])) ![(21,39),(0,17),(27,50),(30,30)] := endPiece (transfer piece165 (by decide) (by decide))

private theorem piece167 : checked node265 10 none ![(29,31),(4,6),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece162 (by decide) (by decide)
  · trivial
  · exact transfer piece163 (by decide) (by decide)
  · exact transfer piece166 (by decide) (by decide)

private theorem piece168 : checked node266 10 none ![(26,31),(4,6),(39,44),(20,20)] := splitPiece (transfer piece161 (by decide) (by decide)) (transfer piece167 (by decide) (by decide))

private theorem piece169 : checked node267 10 none ![(26,31),(0,6),(39,44),(20,20)] := splitPiece (transfer piece148 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

private theorem piece170 : checked node254 9 (some (0,![(23,31),(0,9),(39,50),(11,29)])) ![(19,35),(0,15),(38,38),(3,37)] := endPiece (transfer piece114 (by decide) (by decide))

private theorem piece171 : checked node255 10 none ![(26,28),(0,3),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece170 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece172 : checked node262 9 (some (0,![(25,35),(0,9),(39,50),(11,29)])) ![(30,30),(0,15),(33,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece173 : checked node32 6 (some (0,![(1,49),(0,29),(3,50),(0,9)])) ![(26,26),(0,35),(1,50),(0,17)] := by decide

private theorem piece174 : checked node122 6 (some (0,![(1,49),(0,29),(3,50),(0,9)])) ![(1,49),(26,26),(1,50),(0,17)] := endPiece (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece175 : checked node1 6 (some (0,![(1,49),(0,29),(3,50),(0,9)])) ![(1,49),(0,35),(26,26),(0,17)] := by decide

private theorem piece176 : checked node123 7 none ![(5,49),(1,23),(9,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece173 (by decide) (by decide)
  · exact transfer piece174 (by decide) (by decide)
  · exact transfer piece175 (by decide) (by decide)
  · trivial

private theorem piece177 : checked node124 7 (some (0,![(9,49),(7,17),(15,50),(3,50)])) ![(5,49),(1,23),(9,50),(0,0)] := endPiece (transfer piece176 (by decide) (by decide))

private theorem piece178 : checked node125 8 none ![(13,47),(12,12),(21,50),(13,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece177 (by decide) (by decide)

private theorem piece179 : checked node126 8 (some (0,![(17,43),(0,21),(27,50),(21,39)])) ![(13,47),(12,12),(21,50),(13,47)] := endPiece (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node263 9 none ![(21,39),(0,15),(33,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece179 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece181 : checked node264 9 (some (0,![(25,35),(0,9),(39,50),(11,29)])) ![(21,39),(0,15),(33,50),(30,30)] := endPiece (transfer piece180 (by decide) (by decide))

private theorem piece182 : checked node268 10 none ![(29,31),(0,3),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece172 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece181 (by decide) (by decide)

private theorem piece183 : checked node269 10 none ![(26,31),(0,3),(45,50),(20,20)] := splitPiece (transfer piece171 (by decide) (by decide)) (transfer piece182 (by decide) (by decide))

private theorem piece184 : checked node254 9 (some (0,![(23,31),(0,11),(39,50),(11,29)])) ![(19,35),(0,17),(38,38),(3,37)] := endPiece (transfer piece159 (by decide) (by decide))

private theorem piece185 : checked node255 10 none ![(26,28),(4,6),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece184 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece186 : checked node262 9 (some (0,![(25,35),(0,11),(39,50),(11,29)])) ![(30,30),(0,17),(33,50),(3,37)] := by decide

private theorem piece187 : checked node126 8 (some (0,![(17,43),(0,23),(27,50),(21,39)])) ![(13,47),(12,12),(21,50),(13,47)] := endPiece (transfer piece178 (by decide) (by decide))

private theorem piece188 : checked node263 9 none ![(21,39),(0,17),(33,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece187 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece189 : checked node264 9 (some (0,![(25,35),(0,11),(39,50),(11,29)])) ![(21,39),(0,17),(33,50),(30,30)] := endPiece (transfer piece188 (by decide) (by decide))

private theorem piece190 : checked node268 10 none ![(29,31),(4,6),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece186 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece189 (by decide) (by decide)

private theorem piece191 : checked node269 10 none ![(26,31),(4,6),(45,50),(20,20)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node270 10 none ![(26,31),(0,6),(45,50),(20,20)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece191 (by decide) (by decide))

private theorem piece193 : checked node271 10 none ![(26,31),(0,6),(39,50),(20,20)] := splitPiece (transfer piece169 (by decide) (by decide)) (transfer piece192 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece194 : checked node262 9 (some (0,![(29,41),(0,11),(33,50),(11,29)])) ![(30,30),(0,17),(27,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece195 : checked node131 9 (some (0,![(29,41),(0,11),(33,50),(11,29)])) ![(25,45),(0,17),(30,30),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece196 : checked node32 6 (some (0,![(5,49),(0,29),(1,50),(0,9)])) ![(26,26),(0,35),(1,50),(0,17)] := by decide

private theorem piece197 : checked node122 6 (some (0,![(5,49),(0,29),(1,50),(0,9)])) ![(1,49),(26,26),(1,50),(0,17)] := endPiece (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece198 : checked node1 6 (some (0,![(5,49),(0,29),(1,50),(0,9)])) ![(1,49),(0,35),(26,26),(0,17)] := by decide

private theorem piece199 : checked node123 7 none ![(9,49),(1,23),(3,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece196 (by decide) (by decide)
  · exact transfer piece197 (by decide) (by decide)
  · exact transfer piece198 (by decide) (by decide)
  · trivial

private theorem piece200 : checked node124 7 (some (0,![(13,49),(7,17),(9,50),(3,50)])) ![(9,49),(1,23),(3,50),(0,0)] := endPiece (transfer piece199 (by decide) (by decide))

private theorem piece201 : checked node125 8 none ![(17,49),(12,12),(15,50),(13,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece200 (by decide) (by decide)

private theorem piece202 : checked node126 8 (some (0,![(21,49),(0,23),(21,50),(21,39)])) ![(17,49),(12,12),(15,50),(13,47)] := endPiece (transfer piece201 (by decide) (by decide))

private theorem piece203 : checked node263 9 none ![(25,45),(0,17),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece202 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece204 : checked node264 9 (some (0,![(29,41),(0,11),(33,50),(11,29)])) ![(25,45),(0,17),(27,50),(30,30)] := endPiece (transfer piece203 (by decide) (by decide))

private theorem piece205 : checked node272 10 none ![(32,37),(0,6),(39,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece194 (by decide) (by decide)
  · trivial
  · exact transfer piece195 (by decide) (by decide)
  · exact transfer piece204 (by decide) (by decide)

private theorem piece206 : checked node273 10 none ![(26,37),(0,6),(39,50),(20,20)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece205 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece207 : checked node185 7 (some (0,![(7,47),(0,41),(21,50),(41,50)])) ![(24,24),(0,47),(15,50),(33,50)] := by decide

set_option maxHeartbeats 0 in
private theorem piece208 : checked node14 7 (some (0,![(7,47),(0,41),(21,50),(41,50)])) ![(3,49),(24,24),(15,50),(33,50)] := by decide

private theorem piece209 : checked node249 7 none ![(3,49),(0,47),(24,24),(33,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece53 (by decide) (by decide)
  · exact transfer piece54 (by decide) (by decide)
  · exact transfer piece94 (by decide) (by decide)
  · exact transfer piece95 (by decide) (by decide)

private theorem piece210 : checked node250 7 (some (0,![(7,47),(0,41),(21,50),(41,50)])) ![(3,49),(0,47),(24,24),(33,50)] := endPiece (transfer piece209 (by decide) (by decide))

private theorem piece211 : checked node251 8 none ![(11,43),(0,35),(27,49),(50,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece207 (by decide) (by decide)
  · exact transfer piece208 (by decide) (by decide)
  · exact transfer piece210 (by decide) (by decide)
  · trivial

private theorem piece212 : checked node252 8 (some (0,![(15,39),(0,29),(33,43),(0,47)])) ![(11,43),(0,35),(27,49),(50,50)] := endPiece (transfer piece211 (by decide) (by decide))

private theorem piece213 : checked node253 9 none ![(19,35),(0,23),(38,38),(3,37)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece212 (by decide) (by decide)

private theorem piece214 : checked node254 9 (some (0,![(23,31),(1,17),(33,49),(11,29)])) ![(19,35),(0,23),(38,38),(3,37)] := endPiece (transfer piece213 (by decide) (by decide))

private theorem piece215 : checked node255 10 none ![(26,28),(7,12),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece214 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece216 : checked node262 9 (some (0,![(25,35),(1,17),(33,49),(11,29)])) ![(30,30),(0,23),(27,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece217 : checked node169 9 (some (0,![(25,35),(1,17),(33,49),(11,29)])) ![(21,39),(0,23),(30,30),(3,37)] := by decide

private theorem piece218 : checked node126 8 (some (0,![(17,43),(0,29),(21,50),(21,39)])) ![(13,47),(12,12),(15,50),(13,47)] := endPiece (transfer piece143 (by decide) (by decide))

private theorem piece219 : checked node263 9 none ![(21,39),(0,23),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece218 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece220 : checked node264 9 (some (0,![(25,35),(1,17),(33,49),(11,29)])) ![(21,39),(0,23),(27,50),(30,30)] := endPiece (transfer piece219 (by decide) (by decide))

private theorem piece221 : checked node265 10 none ![(29,31),(7,12),(39,44),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece216 (by decide) (by decide)
  · trivial
  · exact transfer piece217 (by decide) (by decide)
  · exact transfer piece220 (by decide) (by decide)

private theorem piece222 : checked node266 10 none ![(26,31),(7,12),(39,44),(20,20)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece221 (by decide) (by decide))

private theorem piece223 : checked node254 9 (some (0,![(23,31),(1,17),(39,50),(11,29)])) ![(19,35),(0,23),(38,38),(3,37)] := endPiece (transfer piece213 (by decide) (by decide))

private theorem piece224 : checked node255 10 none ![(26,28),(7,12),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece223 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece225 : checked node262 9 (some (0,![(25,35),(1,17),(39,50),(11,29)])) ![(30,30),(0,23),(33,50),(3,37)] := by decide

private theorem piece226 : checked node126 8 (some (0,![(17,43),(0,29),(27,50),(21,39)])) ![(13,47),(12,12),(21,50),(13,47)] := endPiece (transfer piece178 (by decide) (by decide))

private theorem piece227 : checked node263 9 none ![(21,39),(0,23),(33,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece226 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece228 : checked node264 9 (some (0,![(25,35),(1,17),(39,50),(11,29)])) ![(21,39),(0,23),(33,50),(30,30)] := endPiece (transfer piece227 (by decide) (by decide))

private theorem piece229 : checked node268 10 none ![(29,31),(7,12),(45,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece225 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece228 (by decide) (by decide)

private theorem piece230 : checked node269 10 none ![(26,31),(7,12),(45,50),(20,20)] := splitPiece (transfer piece224 (by decide) (by decide)) (transfer piece229 (by decide) (by decide))

private theorem piece231 : checked node274 10 none ![(26,31),(7,12),(39,50),(20,20)] := splitPiece (transfer piece222 (by decide) (by decide)) (transfer piece230 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece232 : checked node262 9 (some (0,![(29,41),(1,17),(33,50),(11,29)])) ![(30,30),(0,23),(27,50),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece233 : checked node131 9 (some (0,![(29,41),(1,17),(33,50),(11,29)])) ![(25,45),(0,23),(30,30),(3,37)] := by decide

private theorem piece234 : checked node126 8 (some (0,![(21,49),(0,29),(21,50),(21,39)])) ![(17,49),(12,12),(15,50),(13,47)] := endPiece (transfer piece201 (by decide) (by decide))

private theorem piece235 : checked node263 9 none ![(25,45),(0,23),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece234 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece236 : checked node264 9 (some (0,![(29,41),(1,17),(33,50),(11,29)])) ![(25,45),(0,23),(27,50),(30,30)] := endPiece (transfer piece235 (by decide) (by decide))

private theorem piece237 : checked node272 10 none ![(32,37),(7,12),(39,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece232 (by decide) (by decide)
  · trivial
  · exact transfer piece233 (by decide) (by decide)
  · exact transfer piece236 (by decide) (by decide)

private theorem piece238 : checked node275 10 none ![(26,37),(7,12),(39,50),(20,20)] := splitPiece (transfer piece231 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

private theorem piece239 : checked node276 10 none ![(26,37),(0,12),(39,50),(20,20)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece238 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece240 : checked node131 9 (some (0,![(35,49),(0,17),(33,50),(11,29)])) ![(31,49),(0,23),(30,30),(3,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece241 : checked node32 6 (some (0,![(11,49),(0,29),(1,50),(0,9)])) ![(26,26),(0,35),(1,50),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece242 : checked node52 5 (some (0,![(3,49),(21,31),(1,50),(0,27)])) ![(28,28),(15,37),(1,50),(0,35)] := by decide

private theorem piece243 : checked node118 5 (some (0,![(3,49),(21,31),(1,50),(0,27)])) ![(1,49),(28,28),(1,50),(0,35)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece244 : checked node120 5 (some (0,![(3,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(28,28),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece245 : checked node14 5 (some (0,![(3,49),(21,31),(1,50),(0,27)])) ![(1,49),(15,37),(1,50),(28,28)] := by decide

private theorem piece246 : checked node121 6 none ![(7,49),(26,26),(1,50),(0,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece242 (by decide) (by decide)
  · exact transfer piece243 (by decide) (by decide)
  · exact transfer piece244 (by decide) (by decide)
  · exact transfer piece245 (by decide) (by decide)

private theorem piece247 : checked node122 6 (some (0,![(11,49),(0,29),(1,50),(0,9)])) ![(7,49),(26,26),(1,50),(0,17)] := endPiece (transfer piece246 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece248 : checked node1 6 (some (0,![(11,49),(0,29),(1,50),(0,9)])) ![(7,49),(0,35),(26,26),(0,17)] := by decide

private theorem piece249 : checked node123 7 none ![(15,49),(1,23),(3,50),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece241 (by decide) (by decide)
  · exact transfer piece247 (by decide) (by decide)
  · exact transfer piece248 (by decide) (by decide)
  · trivial

private theorem piece250 : checked node124 7 (some (0,![(19,49),(7,17),(9,50),(3,50)])) ![(15,49),(1,23),(3,50),(0,0)] := endPiece (transfer piece249 (by decide) (by decide))

private theorem piece251 : checked node125 8 none ![(23,49),(12,12),(15,50),(13,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece250 (by decide) (by decide)

private theorem piece252 : checked node126 8 (some (0,![(27,49),(0,29),(21,50),(21,39)])) ![(23,49),(12,12),(15,50),(13,47)] := endPiece (transfer piece251 (by decide) (by decide))

private theorem piece253 : checked node263 9 none ![(31,49),(0,23),(27,50),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece252 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece254 : checked node264 9 (some (0,![(35,49),(0,17),(33,50),(11,29)])) ![(31,49),(0,23),(27,50),(30,30)] := endPiece (transfer piece253 (by decide) (by decide))

private theorem piece255 : checked node277 10 none ![(38,49),(0,12),(39,50),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece240 (by decide) (by decide)
  · exact transfer piece254 (by decide) (by decide)

private theorem piece256 : checked node278 10 none ![(26,49),(0,12),(39,50),(20,20)] := splitPiece (transfer piece239 (by decide) (by decide)) (transfer piece255 (by decide) (by decide))

private theorem piece257 : checked node279 10 none ![(26,49),(0,12),(26,50),(20,20)] := splitPiece (transfer piece103 (by decide) (by decide)) (transfer piece256 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece258 : checked node7 10 none ![(26,49),(13,24),(26,50),(20,20)] := by decide

private theorem piece259 : checked node280 10 none ![(26,49),(0,24),(26,50),(20,20)] := splitPiece (transfer piece257 (by decide) (by decide)) (transfer piece258 (by decide) (by decide))

private theorem piece260 : checked node281 10 none ![(1,49),(0,24),(26,50),(20,20)] := splitPiece (transfer piece102 (by decide) (by decide)) (transfer piece259 (by decide) (by decide))

private theorem piece261 : checked node282 10 none ![(1,49),(0,24),(1,50),(20,20)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece260 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece262 : checked node7 10 none ![(1,49),(25,49),(1,50),(20,20)] := by decide

private theorem piece263 : checked node283 10 none ![(1,49),(0,49),(1,50),(20,20)] := splitPiece (transfer piece261 (by decide) (by decide)) (transfer piece262 (by decide) (by decide))

private theorem piece264 : checked node284 10 (some (0,![(1,49),(0,49),(1,50),(0,50)])) ![(1,49),(0,49),(1,50),(20,20)] := endPiece (transfer piece263 (by decide) (by decide))

private theorem piece265 : checked node285 11 none ![(1,49),(0,49),(1,50),(0,50)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece26 (by decide) (by decide)
  · exact transfer piece40 (by decide) (by decide)
  · exact transfer piece264 (by decide) (by decide)

private theorem dead : checked node285 11 none (cap) := transfer piece265 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![16,24,24,36] : Fin 4 → ℝ) i) : 2*L ≤ 100*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<25) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node285 11 dead T (h.shift n0)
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
    U<(25/8:ℝ)*a ∨ U<(25/12:ℝ)*c ∨ U<(25/18:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/100) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric25

end Patrolling
