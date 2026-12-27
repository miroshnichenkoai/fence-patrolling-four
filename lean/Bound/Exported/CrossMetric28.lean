import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric28

private def cap : CenteredBox 4 := ![(0,55),(1,55),(1,56),(0,56)]

def pos (i : Fin 1) (j : Fin 29) : ℕ :=
  (#[#[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162,168]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,24,54,78]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56],
    #[17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56],
    #[25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,16,36,52]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56],
    #[17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6,12,27,39]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,8,18,26]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 57) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,56,56,56,56,56,56,56,56,56,56]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 3 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1]]

private def lo : Fin 3 → Fin 3 → Fin 4 → MetricCell 28 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1]]

private def hi : Fin 3 → Fin 3 → Fin 4 → MetricCell 28 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1]]

private def angle (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 3 → ℝ := ![2/3,1/2,1/3]

private def node0 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .midState node0

private def node2 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .ask 18 ![.empty, .empty, node3, .empty]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node5]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .split 3 28 node2 node0

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 14 ![node9, .empty, .empty, node3]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node13 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node14 : MidTree 4 := .endState node13

private def node15 : MidTree 4 := .ask 15 ![.empty, .empty, node14, .empty]

private def node16 : MidTree 4 := .ask 17 ![.empty, .empty, node14, .empty]

private def node17 : MidTree 4 := .endState node0

private def node18 : MidTree 4 := .ask 13 ![.empty, .empty, node14, node17]

private def node19 : MidTree 4 := .ask 19 ![.empty, .empty, node14, .empty]

private def node20 : MidTree 4 := .split 0 34 node19 node15

private def node21 : MidTree 4 := .split 2 36 node2 node20

private def node22 : MidTree 4 := .split 1 12 node18 node21

private def node23 : MidTree 4 := .split 0 29 node16 node22

private def node24 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node17]

private def node25 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node26 : MidTree 4 := .split 0 34 node19 node25

private def node27 : MidTree 4 := .split 2 50 node20 node26

private def node28 : MidTree 4 := .split 1 12 node24 node27

private def node29 : MidTree 4 := .split 0 29 node16 node28

private def node30 : MidTree 4 := .split 2 43 node23 node29

private def node31 : MidTree 4 := .split 0 19 node15 node30

private def node32 : MidTree 4 := .split 2 29 node12 node31

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .ask 2 ![node7, .empty, node11, node33]

private def node35 : MidTree 4 := .endState node34

private def node36 : MidTree 4 := .askAt 2 6 ![node1, node35, .empty, .empty]

private def node37 : MidTree 4 := .endState node36

private def node38 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node37]

private def node39 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node40 : MidTree 4 := .split 0 3 node39 node0

private def node41 : MidTree 4 := .split 3 51 node40 node40

private def node42 : MidTree 4 := .split 2 32 node41 node41

private def node43 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node44 : MidTree 4 := .split 2 32 node41 node43

private def node45 : MidTree 4 := .split 1 23 node42 node44

private def node46 : MidTree 4 := .split 0 7 node45 node0

private def node47 : MidTree 4 := .split 2 44 node41 node41

private def node48 : MidTree 4 := .split 1 23 node47 node43

private def node49 : MidTree 4 := .split 0 7 node48 node0

private def node50 : MidTree 4 := .split 2 38 node46 node49

private def node51 : MidTree 4 := .split 1 37 node44 node44

private def node52 : MidTree 4 := .split 0 7 node51 node0

private def node53 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node54 : MidTree 4 := .split 2 38 node52 node53

private def node55 : MidTree 4 := .split 1 30 node50 node54

private def node56 : MidTree 4 := .midState node55

private def node57 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node56]

private def node58 : MidTree 4 := .endState node57

private def node59 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node60 : MidTree 4 := .split 3 25 node59 node0

private def node61 : MidTree 4 := .split 3 25 node13 node0

private def node62 : MidTree 4 := .split 2 26 node60 node61

private def node63 : MidTree 4 := .split 3 33 node62 node0

private def node64 : MidTree 4 := .midState node63

private def node65 : MidTree 4 := .midState node13

private def node66 : MidTree 4 := .askAt 1 3 ![node64, .empty, .empty, node65]

private def node67 : MidTree 4 := .midState node2

private def node68 : MidTree 4 := .askAt 2 4 ![.empty, .empty, .empty, node67]

private def node69 : MidTree 4 := .split 2 27 node66 node68

private def node70 : MidTree 4 := .split 1 30 node69 node69

private def node71 : MidTree 4 := .split 3 30 node13 node0

private def node72 : MidTree 4 := .split 2 26 node71 node71

private def node73 : MidTree 4 := .split 3 38 node72 node0

private def node74 : MidTree 4 := .midState node73

private def node75 : MidTree 4 := .askAt 1 3 ![node74, .empty, .empty, .empty]

private def node76 : MidTree 4 := .split 2 27 node75 node39

private def node77 : MidTree 4 := .split 1 30 node76 node76

private def node78 : MidTree 4 := .split 3 35 node70 node77

private def node79 : MidTree 4 := .split 0 4 node78 node0

private def node80 : MidTree 4 := .askAt 2 3 ![.empty, .empty, .empty, node65]

private def node81 : MidTree 4 := .midState node39

private def node82 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node81]

private def node83 : MidTree 4 := .split 2 32 node80 node82

private def node84 : MidTree 4 := .split 0 1 node83 node83

private def node85 : MidTree 4 := .split 1 28 node84 node84

private def node86 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node87 : MidTree 4 := .split 3 33 node85 node86

private def node88 : MidTree 4 := .askAt 2 27 ![.empty, .empty, .empty, node81]

private def node89 : MidTree 4 := .split 2 33 node87 node88

private def node90 : MidTree 4 := .askAt 2 4 ![.empty, .empty, .empty, node65]

private def node91 : MidTree 4 := .split 2 30 node40 node40

private def node92 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node93 : MidTree 4 := .split 2 30 node40 node92

private def node94 : MidTree 4 := .split 3 39 node91 node93

private def node95 : MidTree 4 := .split 1 27 node94 node94

private def node96 : MidTree 4 := .split 2 36 node40 node40

private def node97 : MidTree 4 := .split 3 39 node96 node92

private def node98 : MidTree 4 := .split 1 27 node97 node97

private def node99 : MidTree 4 := .split 2 33 node95 node98

private def node100 : MidTree 4 := .midState node99

private def node101 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node100]

private def node102 : MidTree 4 := .split 2 32 node90 node101

private def node103 : MidTree 4 := .split 1 29 node94 node94

private def node104 : MidTree 4 := .split 1 29 node97 node97

private def node105 : MidTree 4 := .split 2 33 node103 node104

private def node106 : MidTree 4 := .midState node105

private def node107 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node106]

private def node108 : MidTree 4 := .split 2 32 node90 node107

private def node109 : MidTree 4 := .split 1 28 node102 node108

private def node110 : MidTree 4 := .split 3 33 node109 node39

private def node111 : MidTree 4 := .midState node92

private def node112 : MidTree 4 := .askAt 2 27 ![.empty, .empty, .empty, node111]

private def node113 : MidTree 4 := .split 2 33 node110 node112

private def node114 : MidTree 4 := .split 0 2 node89 node113

private def node115 : MidTree 4 := .split 1 32 node83 node83

private def node116 : MidTree 4 := .split 0 1 node115 node115

private def node117 : MidTree 4 := .split 3 33 node116 node86

private def node118 : MidTree 4 := .split 2 33 node117 node88

private def node119 : MidTree 4 := .split 1 31 node94 node94

private def node120 : MidTree 4 := .split 1 31 node97 node97

private def node121 : MidTree 4 := .split 2 33 node119 node120

private def node122 : MidTree 4 := .midState node121

private def node123 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node122]

private def node124 : MidTree 4 := .split 2 32 node90 node123

private def node125 : MidTree 4 := .split 1 33 node94 node94

private def node126 : MidTree 4 := .split 1 33 node97 node97

private def node127 : MidTree 4 := .split 2 33 node125 node126

private def node128 : MidTree 4 := .midState node127

private def node129 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node128]

private def node130 : MidTree 4 := .split 2 32 node90 node129

private def node131 : MidTree 4 := .split 1 32 node124 node130

private def node132 : MidTree 4 := .split 3 33 node131 node39

private def node133 : MidTree 4 := .split 2 33 node132 node112

private def node134 : MidTree 4 := .split 0 2 node118 node133

private def node135 : MidTree 4 := .split 1 30 node114 node134

private def node136 : MidTree 4 := .split 3 35 node135 node39

private def node137 : MidTree 4 := .split 0 4 node136 node0

private def node138 : MidTree 4 := .split 2 30 node79 node137

private def node139 : MidTree 4 := .split 3 30 node13 node138

private def node140 : MidTree 4 := .midState node139

private def node141 : MidTree 4 := .split 3 29 node13 node0

private def node142 : MidTree 4 := .split 2 25 node141 node141

private def node143 : MidTree 4 := .split 3 38 node142 node0

private def node144 : MidTree 4 := .midState node143

private def node145 : MidTree 4 := .ask 3 ![node144, .empty, .empty, .empty]

private def node146 : MidTree 4 := .split 0 4 node39 node0

private def node147 : MidTree 4 := .split 1 24 node146 node146

private def node148 : MidTree 4 := .split 2 26 node145 node147

private def node149 : MidTree 4 := .split 0 2 node86 node148

private def node150 : MidTree 4 := .split 1 28 node146 node146

private def node151 : MidTree 4 := .split 2 26 node145 node150

private def node152 : MidTree 4 := .split 0 2 node86 node151

private def node153 : MidTree 4 := .split 1 26 node149 node152

private def node154 : MidTree 4 := .split 2 29 node153 node92

private def node155 : MidTree 4 := .split 0 5 node154 node0

private def node156 : MidTree 4 := .split 1 32 node146 node146

private def node157 : MidTree 4 := .split 2 26 node145 node156

private def node158 : MidTree 4 := .split 0 2 node86 node157

private def node159 : MidTree 4 := .split 2 26 node145 node146

private def node160 : MidTree 4 := .split 0 2 node86 node159

private def node161 : MidTree 4 := .split 1 34 node158 node160

private def node162 : MidTree 4 := .split 2 29 node161 node92

private def node163 : MidTree 4 := .split 0 5 node162 node0

private def node164 : MidTree 4 := .split 1 30 node155 node163

private def node165 : MidTree 4 := .endState node164

private def node166 : MidTree 4 := .split 2 23 node140 node165

private def node167 : MidTree 4 := .split 0 5 node92 node0

private def node168 : MidTree 4 := .split 1 30 node167 node167

private def node169 : MidTree 4 := .split 2 45 node168 node168

private def node170 : MidTree 4 := .endState node169

private def node171 : MidTree 4 := .split 2 34 node166 node170

private def node172 : MidTree 4 := .askAt 2 19 ![.empty, .empty, node58, node171]

private def node173 : MidTree 4 := .split 2 29 node13 node172

private def node174 : MidTree 4 := .endState node173

private def node175 : MidTree 4 := .ask 15 ![.empty, node174, node14, .empty]

private def node176 : MidTree 4 := .endState node175

private def node177 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node176]

private def node178 : MidTree 4 := .endState node177

private def node179 : MidTree 4 := .split 3 28 node13 node0

private def node180 : MidTree 4 := .endState node179

private def node181 : MidTree 4 := .ask 19 ![.empty, .empty, node180, node17]

private def node182 : MidTree 4 := .endState node181

private def node183 : MidTree 4 := .endState node61

private def node184 : MidTree 4 := .ask 13 ![.empty, node182, node183, node17]

private def node185 : MidTree 4 := .endState node184

private def node186 : MidTree 4 := .split 0 6 node42 node0

private def node187 : MidTree 4 := .split 2 32 node41 node92

private def node188 : MidTree 4 := .split 0 6 node187 node0

private def node189 : MidTree 4 := .split 1 23 node186 node188

private def node190 : MidTree 4 := .split 0 6 node47 node0

private def node191 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node192 : MidTree 4 := .split 1 23 node190 node191

private def node193 : MidTree 4 := .split 2 38 node189 node192

private def node194 : MidTree 4 := .split 0 12 node193 node0

private def node195 : MidTree 4 := .split 1 37 node187 node187

private def node196 : MidTree 4 := .split 0 6 node195 node0

private def node197 : MidTree 4 := .split 2 38 node196 node191

private def node198 : MidTree 4 := .split 0 12 node197 node0

private def node199 : MidTree 4 := .split 1 30 node194 node198

private def node200 : MidTree 4 := .midState node199

private def node201 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, node200]

private def node202 : MidTree 4 := .endState node201

private def node203 : MidTree 4 := .split 2 29 node60 node61

private def node204 : MidTree 4 := .split 3 32 node203 node0

private def node205 : MidTree 4 := .midState node204

private def node206 : MidTree 4 := .askAt 2 4 ![node205, .empty, .empty, node65]

private def node207 : MidTree 4 := .split 3 41 node40 node40

private def node208 : MidTree 4 := .split 1 27 node207 node207

private def node209 : MidTree 4 := .split 3 41 node40 node43

private def node210 : MidTree 4 := .split 1 27 node209 node209

private def node211 : MidTree 4 := .split 2 34 node208 node210

private def node212 : MidTree 4 := .midState node211

private def node213 : MidTree 4 := .askAt 2 27 ![.empty, .empty, .empty, node212]

private def node214 : MidTree 4 := .split 2 31 node206 node213

private def node215 : MidTree 4 := .split 1 33 node207 node207

private def node216 : MidTree 4 := .split 1 33 node209 node209

private def node217 : MidTree 4 := .split 2 34 node215 node216

private def node218 : MidTree 4 := .midState node217

private def node219 : MidTree 4 := .askAt 2 27 ![.empty, .empty, .empty, node218]

private def node220 : MidTree 4 := .split 2 31 node206 node219

private def node221 : MidTree 4 := .split 1 30 node214 node220

private def node222 : MidTree 4 := .split 0 5 node221 node0

private def node223 : MidTree 4 := .split 3 38 node146 node146

private def node224 : MidTree 4 := .split 2 29 node223 node92

private def node225 : MidTree 4 := .split 1 27 node224 node224

private def node226 : MidTree 4 := .split 0 2 node86 node225

private def node227 : MidTree 4 := .split 2 29 node146 node92

private def node228 : MidTree 4 := .split 1 27 node227 node227

private def node229 : MidTree 4 := .split 0 2 node86 node228

private def node230 : MidTree 4 := .split 3 40 node226 node229

private def node231 : MidTree 4 := .split 2 31 node230 node92

private def node232 : MidTree 4 := .split 1 33 node224 node224

private def node233 : MidTree 4 := .split 0 2 node86 node232

private def node234 : MidTree 4 := .split 1 33 node227 node227

private def node235 : MidTree 4 := .split 0 2 node86 node234

private def node236 : MidTree 4 := .split 3 40 node233 node235

private def node237 : MidTree 4 := .split 2 31 node236 node92

private def node238 : MidTree 4 := .split 1 30 node231 node237

private def node239 : MidTree 4 := .split 0 5 node238 node0

private def node240 : MidTree 4 := .split 3 36 node222 node239

private def node241 : MidTree 4 := .midState node240

private def node242 : MidTree 4 := .endState node168

private def node243 : MidTree 4 := .split 2 29 node241 node242

private def node244 : MidTree 4 := .split 0 10 node243 node17

private def node245 : MidTree 4 := .split 2 47 node168 node168

private def node246 : MidTree 4 := .split 0 10 node245 node0

private def node247 : MidTree 4 := .endState node246

private def node248 : MidTree 4 := .split 2 38 node244 node247

private def node249 : MidTree 4 := .ask 19 ![.empty, .empty, node202, node248]

private def node250 : MidTree 4 := .split 2 38 node13 node249

private def node251 : MidTree 4 := .endState node250

private def node252 : MidTree 4 := .split 3 18 node13 node179

private def node253 : MidTree 4 := .endState node252

private def node254 : MidTree 4 := .ask 19 ![.empty, .empty, node253, .empty]

private def node255 : MidTree 4 := .endState node254

private def node256 : MidTree 4 := .split 3 27 node13 node0

private def node257 : MidTree 4 := .split 1 26 node256 node256

private def node258 : MidTree 4 := .split 0 29 node257 node257

private def node259 : MidTree 4 := .split 0 29 node256 node256

private def node260 : MidTree 4 := .split 1 30 node258 node259

private def node261 : MidTree 4 := .split 3 23 node13 node260

private def node262 : MidTree 4 := .split 3 15 node13 node261

private def node263 : MidTree 4 := .endState node262

private def node264 : MidTree 4 := .ask 19 ![.empty, .empty, node263, .empty]

private def node265 : MidTree 4 := .endState node264

private def node266 : MidTree 4 := .split 1 23 node256 node256

private def node267 : MidTree 4 := .split 0 32 node266 node266

private def node268 : MidTree 4 := .split 3 23 node13 node267

private def node269 : MidTree 4 := .split 1 33 node256 node256

private def node270 : MidTree 4 := .split 0 32 node269 node269

private def node271 : MidTree 4 := .split 3 23 node13 node270

private def node272 : MidTree 4 := .split 1 28 node268 node271

private def node273 : MidTree 4 := .split 3 15 node13 node272

private def node274 : MidTree 4 := .endState node273

private def node275 : MidTree 4 := .ask 19 ![.empty, .empty, node274, .empty]

private def node276 : MidTree 4 := .split 3 26 node13 node0

private def node277 : MidTree 4 := .split 0 31 node276 node276

private def node278 : MidTree 4 := .split 1 28 node277 node277

private def node279 : MidTree 4 := .split 3 31 node278 node0

private def node280 : MidTree 4 := .split 3 20 node13 node279

private def node281 : MidTree 4 := .endState node280

private def node282 : MidTree 4 := .ask 19 ![.empty, .empty, node281, node17]

private def node283 : MidTree 4 := .midState node282

private def node284 : MidTree 4 := .askAt 1 13 ![.empty, node283, node3, node17]

private def node285 : MidTree 4 := .split 3 26 node59 node0

private def node286 : MidTree 4 := .split 0 33 node285 node285

private def node287 : MidTree 4 := .split 3 26 node2 node0

private def node288 : MidTree 4 := .split 0 33 node287 node287

private def node289 : MidTree 4 := .split 1 36 node286 node288

private def node290 : MidTree 4 := .split 3 31 node289 node0

private def node291 : MidTree 4 := .split 3 20 node2 node290

private def node292 : MidTree 4 := .endState node291

private def node293 : MidTree 4 := .ask 13 ![.empty, .empty, node292, node17]

private def node294 : MidTree 4 := .midState node293

private def node295 : MidTree 4 := .askAt 1 19 ![.empty, node294, node14, .empty]

private def node296 : MidTree 4 := .split 0 32 node284 node295

private def node297 : MidTree 4 := .split 0 31 node256 node256

private def node298 : MidTree 4 := .split 1 28 node297 node297

private def node299 : MidTree 4 := .split 3 32 node298 node0

private def node300 : MidTree 4 := .split 3 21 node13 node299

private def node301 : MidTree 4 := .endState node300

private def node302 : MidTree 4 := .ask 19 ![.empty, .empty, node301, node17]

private def node303 : MidTree 4 := .midState node302

private def node304 : MidTree 4 := .askAt 1 13 ![.empty, node303, node14, node17]

private def node305 : MidTree 4 := .split 3 27 node2 node0

private def node306 : MidTree 4 := .split 0 33 node305 node305

private def node307 : MidTree 4 := .split 1 36 node306 node306

private def node308 : MidTree 4 := .split 3 32 node307 node0

private def node309 : MidTree 4 := .split 3 21 node2 node308

private def node310 : MidTree 4 := .endState node309

private def node311 : MidTree 4 := .ask 13 ![.empty, .empty, node310, node17]

private def node312 : MidTree 4 := .midState node311

private def node313 : MidTree 4 := .askAt 1 19 ![.empty, node312, node14, .empty]

private def node314 : MidTree 4 := .split 0 32 node304 node313

private def node315 : MidTree 4 := .split 3 1 node296 node314

private def node316 : MidTree 4 := .split 2 37 node13 node315

private def node317 : MidTree 4 := .split 0 31 node179 node179

private def node318 : MidTree 4 := .split 1 28 node317 node317

private def node319 : MidTree 4 := .split 3 34 node318 node0

private def node320 : MidTree 4 := .split 3 22 node13 node319

private def node321 : MidTree 4 := .endState node320

private def node322 : MidTree 4 := .ask 19 ![.empty, .empty, node321, node17]

private def node323 : MidTree 4 := .midState node322

private def node324 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node325 : MidTree 4 := .split 0 31 node305 node305

private def node326 : MidTree 4 := .split 1 27 node325 node325

private def node327 : MidTree 4 := .split 3 23 node324 node326

private def node328 : MidTree 4 := .split 1 37 node305 node305

private def node329 : MidTree 4 := .split 0 31 node328 node328

private def node330 : MidTree 4 := .split 3 23 node324 node329

private def node331 : MidTree 4 := .split 1 32 node327 node330

private def node332 : MidTree 4 := .split 3 15 node324 node331

private def node333 : MidTree 4 := .endState node332

private def node334 : MidTree 4 := .askAt 1 13 ![.empty, node323, node333, node17]

private def node335 : MidTree 4 := .split 0 33 node8 node8

private def node336 : MidTree 4 := .split 1 36 node335 node335

private def node337 : MidTree 4 := .split 3 34 node336 node0

private def node338 : MidTree 4 := .split 3 22 node2 node337

private def node339 : MidTree 4 := .endState node338

private def node340 : MidTree 4 := .ask 13 ![.empty, .empty, node339, node17]

private def node341 : MidTree 4 := .midState node340

private def node342 : MidTree 4 := .split 0 33 node256 node256

private def node343 : MidTree 4 := .split 1 27 node342 node342

private def node344 : MidTree 4 := .split 3 23 node13 node343

private def node345 : MidTree 4 := .split 1 37 node256 node256

private def node346 : MidTree 4 := .split 0 33 node345 node345

private def node347 : MidTree 4 := .split 3 23 node13 node346

private def node348 : MidTree 4 := .split 1 32 node344 node347

private def node349 : MidTree 4 := .split 3 15 node13 node348

private def node350 : MidTree 4 := .endState node349

private def node351 : MidTree 4 := .askAt 1 19 ![.empty, node341, node350, .empty]

private def node352 : MidTree 4 := .split 0 32 node334 node351

private def node353 : MidTree 4 := .split 2 37 node13 node352

private def node354 : MidTree 4 := .split 3 3 node316 node353

private def node355 : MidTree 4 := .split 3 3 node315 node352

private def node356 : MidTree 4 := .split 2 39 node354 node355

private def node357 : MidTree 4 := .split 1 30 node275 node356

private def node358 : MidTree 4 := .split 3 19 node13 node141

private def node359 : MidTree 4 := .endState node358

private def node360 : MidTree 4 := .ask 19 ![.empty, .empty, node359, node17]

private def node361 : MidTree 4 := .split 0 31 node141 node141

private def node362 : MidTree 4 := .split 1 28 node361 node361

private def node363 : MidTree 4 := .split 3 35 node362 node0

private def node364 : MidTree 4 := .split 3 23 node13 node363

private def node365 : MidTree 4 := .endState node364

private def node366 : MidTree 4 := .ask 19 ![.empty, .empty, node365, node17]

private def node367 : MidTree 4 := .midState node366

private def node368 : MidTree 4 := .split 1 32 node60 node60

private def node369 : MidTree 4 := .split 3 16 node324 node368

private def node370 : MidTree 4 := .endState node369

private def node371 : MidTree 4 := .askAt 1 13 ![.empty, node367, node370, node17]

private def node372 : MidTree 4 := .split 0 33 node141 node141

private def node373 : MidTree 4 := .split 1 36 node372 node372

private def node374 : MidTree 4 := .split 3 35 node373 node0

private def node375 : MidTree 4 := .split 3 23 node2 node374

private def node376 : MidTree 4 := .endState node375

private def node377 : MidTree 4 := .ask 13 ![.empty, .empty, node376, node17]

private def node378 : MidTree 4 := .midState node377

private def node379 : MidTree 4 := .split 1 32 node61 node61

private def node380 : MidTree 4 := .split 3 16 node13 node379

private def node381 : MidTree 4 := .endState node380

private def node382 : MidTree 4 := .askAt 1 19 ![.empty, node378, node381, .empty]

private def node383 : MidTree 4 := .split 0 32 node371 node382

private def node384 : MidTree 4 := .split 0 28 node179 node179

private def node385 : MidTree 4 := .split 1 23 node384 node384

private def node386 : MidTree 4 := .split 3 31 node385 node0

private def node387 : MidTree 4 := .split 1 23 node179 node179

private def node388 : MidTree 4 := .split 3 31 node387 node0

private def node389 : MidTree 4 := .split 0 31 node386 node388

private def node390 : MidTree 4 := .split 1 33 node384 node384

private def node391 : MidTree 4 := .split 3 31 node390 node0

private def node392 : MidTree 4 := .split 1 33 node179 node179

private def node393 : MidTree 4 := .split 3 31 node392 node0

private def node394 : MidTree 4 := .split 0 31 node391 node393

private def node395 : MidTree 4 := .split 1 28 node389 node394

private def node396 : MidTree 4 := .split 3 37 node395 node0

private def node397 : MidTree 4 := .split 3 24 node13 node396

private def node398 : MidTree 4 := .endState node397

private def node399 : MidTree 4 := .ask 19 ![.empty, .empty, node398, node17]

private def node400 : MidTree 4 := .midState node399

private def node401 : MidTree 4 := .split 1 32 node285 node285

private def node402 : MidTree 4 := .split 3 17 node324 node401

private def node403 : MidTree 4 := .endState node402

private def node404 : MidTree 4 := .askAt 1 13 ![.empty, node400, node403, node17]

private def node405 : MidTree 4 := .split 0 30 node8 node8

private def node406 : MidTree 4 := .split 1 31 node405 node405

private def node407 : MidTree 4 := .split 3 31 node406 node0

private def node408 : MidTree 4 := .split 1 31 node8 node8

private def node409 : MidTree 4 := .split 3 31 node408 node0

private def node410 : MidTree 4 := .split 0 33 node407 node409

private def node411 : MidTree 4 := .split 1 41 node405 node405

private def node412 : MidTree 4 := .split 3 31 node411 node0

private def node413 : MidTree 4 := .split 1 41 node8 node8

private def node414 : MidTree 4 := .split 3 31 node413 node0

private def node415 : MidTree 4 := .split 0 33 node412 node414

private def node416 : MidTree 4 := .split 1 36 node410 node415

private def node417 : MidTree 4 := .split 3 37 node416 node0

private def node418 : MidTree 4 := .split 3 24 node2 node417

private def node419 : MidTree 4 := .endState node418

private def node420 : MidTree 4 := .ask 13 ![.empty, .empty, node419, node17]

private def node421 : MidTree 4 := .midState node420

private def node422 : MidTree 4 := .split 1 32 node276 node276

private def node423 : MidTree 4 := .split 3 17 node13 node422

private def node424 : MidTree 4 := .endState node423

private def node425 : MidTree 4 := .askAt 1 19 ![.empty, node421, node424, .empty]

private def node426 : MidTree 4 := .split 0 32 node404 node425

private def node427 : MidTree 4 := .split 3 8 node383 node426

private def node428 : MidTree 4 := .split 2 37 node13 node427

private def node429 : MidTree 4 := .endState node276

private def node430 : MidTree 4 := .ask 19 ![.empty, .empty, node429, node17]

private def node431 : MidTree 4 := .midState node430

private def node432 : MidTree 4 := .split 3 19 node324 node141

private def node433 : MidTree 4 := .endState node432

private def node434 : MidTree 4 := .askAt 1 13 ![.empty, node431, node433, node17]

private def node435 : MidTree 4 := .endState node287

private def node436 : MidTree 4 := .ask 13 ![.empty, .empty, node435, node17]

private def node437 : MidTree 4 := .midState node436

private def node438 : MidTree 4 := .askAt 1 19 ![.empty, node437, node359, node17]

private def node439 : MidTree 4 := .split 0 32 node434 node438

private def node440 : MidTree 4 := .split 2 37 node13 node439

private def node441 : MidTree 4 := .split 3 10 node428 node440

private def node442 : MidTree 4 := .split 3 10 node427 node439

private def node443 : MidTree 4 := .split 2 39 node441 node442

private def node444 : MidTree 4 := .split 1 30 node360 node443

private def node445 : MidTree 4 := .split 3 6 node357 node444

private def node446 : MidTree 4 := .split 2 35 node2 node445

private def node447 : MidTree 4 := .askAt 1 13 ![.empty, node283, .empty, node17]

private def node448 : MidTree 4 := .split 0 32 node447 node295

private def node449 : MidTree 4 := .askAt 1 13 ![.empty, node303, .empty, node17]

private def node450 : MidTree 4 := .split 0 32 node449 node313

private def node451 : MidTree 4 := .split 3 1 node448 node450

private def node452 : MidTree 4 := .split 2 44 node315 node451

private def node453 : MidTree 4 := .askAt 1 13 ![.empty, node323, .empty, node17]

private def node454 : MidTree 4 := .split 0 32 node453 node351

private def node455 : MidTree 4 := .split 2 44 node352 node454

private def node456 : MidTree 4 := .split 3 3 node452 node455

private def node457 : MidTree 4 := .split 3 3 node451 node454

private def node458 : MidTree 4 := .split 2 46 node456 node457

private def node459 : MidTree 4 := .split 1 30 node275 node458

private def node460 : MidTree 4 := .askAt 1 13 ![.empty, node367, .empty, node17]

private def node461 : MidTree 4 := .split 0 32 node460 node382

private def node462 : MidTree 4 := .askAt 1 13 ![.empty, node400, .empty, node17]

private def node463 : MidTree 4 := .split 0 32 node462 node425

private def node464 : MidTree 4 := .split 3 8 node461 node463

private def node465 : MidTree 4 := .split 2 44 node427 node464

private def node466 : MidTree 4 := .askAt 1 13 ![.empty, node431, .empty, node17]

private def node467 : MidTree 4 := .split 0 32 node466 node438

private def node468 : MidTree 4 := .split 2 44 node439 node467

private def node469 : MidTree 4 := .split 3 10 node465 node468

private def node470 : MidTree 4 := .split 3 10 node464 node467

private def node471 : MidTree 4 := .split 2 46 node469 node470

private def node472 : MidTree 4 := .split 1 30 node360 node471

private def node473 : MidTree 4 := .split 3 6 node459 node472

private def node474 : MidTree 4 := .split 2 51 node451 node451

private def node475 : MidTree 4 := .split 2 51 node454 node454

private def node476 : MidTree 4 := .split 3 3 node474 node475

private def node477 : MidTree 4 := .midState node24

private def node478 : MidTree 4 := .askAt 1 19 ![.empty, node477, node14, .empty]

private def node479 : MidTree 4 := .split 0 32 node447 node478

private def node480 : MidTree 4 := .split 0 32 node449 node478

private def node481 : MidTree 4 := .split 3 1 node479 node480

private def node482 : MidTree 4 := .askAt 1 19 ![.empty, node477, node350, .empty]

private def node483 : MidTree 4 := .split 0 32 node453 node482

private def node484 : MidTree 4 := .split 3 3 node481 node483

private def node485 : MidTree 4 := .split 2 53 node476 node484

private def node486 : MidTree 4 := .split 1 30 node275 node485

private def node487 : MidTree 4 := .split 2 51 node464 node464

private def node488 : MidTree 4 := .split 2 51 node467 node467

private def node489 : MidTree 4 := .split 3 10 node487 node488

private def node490 : MidTree 4 := .askAt 1 19 ![.empty, node477, node381, .empty]

private def node491 : MidTree 4 := .split 0 32 node460 node490

private def node492 : MidTree 4 := .askAt 1 19 ![.empty, node477, node424, .empty]

private def node493 : MidTree 4 := .split 0 32 node462 node492

private def node494 : MidTree 4 := .split 3 8 node491 node493

private def node495 : MidTree 4 := .askAt 1 19 ![.empty, node477, node359, node17]

private def node496 : MidTree 4 := .split 0 32 node466 node495

private def node497 : MidTree 4 := .split 3 10 node494 node496

private def node498 : MidTree 4 := .split 2 53 node489 node497

private def node499 : MidTree 4 := .split 1 30 node360 node498

private def node500 : MidTree 4 := .split 3 6 node486 node499

private def node501 : MidTree 4 := .split 2 49 node473 node500

private def node502 : MidTree 4 := .split 2 42 node446 node501

private def node503 : MidTree 4 := .midState node502

private def node504 : MidTree 4 := .split 0 31 node265 node503

private def node505 : MidTree 4 := .split 0 31 node255 node503

private def node506 : MidTree 4 := .split 3 6 node504 node505

private def node507 : MidTree 4 := .split 2 41 node315 node315

private def node508 : MidTree 4 := .split 2 41 node352 node352

private def node509 : MidTree 4 := .split 3 3 node507 node508

private def node510 : MidTree 4 := .split 1 30 node275 node509

private def node511 : MidTree 4 := .split 2 45 node451 node451

private def node512 : MidTree 4 := .split 2 45 node454 node454

private def node513 : MidTree 4 := .split 3 3 node511 node512

private def node514 : MidTree 4 := .split 1 30 node275 node513

private def node515 : MidTree 4 := .split 2 43 node510 node514

private def node516 : MidTree 4 := .split 2 41 node427 node427

private def node517 : MidTree 4 := .split 2 41 node439 node439

private def node518 : MidTree 4 := .split 3 10 node516 node517

private def node519 : MidTree 4 := .split 1 30 node360 node518

private def node520 : MidTree 4 := .split 2 45 node464 node464

private def node521 : MidTree 4 := .split 2 45 node467 node467

private def node522 : MidTree 4 := .split 3 10 node520 node521

private def node523 : MidTree 4 := .split 1 30 node360 node522

private def node524 : MidTree 4 := .split 2 43 node519 node523

private def node525 : MidTree 4 := .split 3 6 node515 node524

private def node526 : MidTree 4 := .split 2 50 node451 node451

private def node527 : MidTree 4 := .split 2 50 node454 node454

private def node528 : MidTree 4 := .split 3 3 node526 node527

private def node529 : MidTree 4 := .split 1 30 node275 node528

private def node530 : MidTree 4 := .split 2 54 node451 node481

private def node531 : MidTree 4 := .split 2 54 node454 node483

private def node532 : MidTree 4 := .split 3 3 node530 node531

private def node533 : MidTree 4 := .split 1 30 node275 node532

private def node534 : MidTree 4 := .split 2 52 node529 node533

private def node535 : MidTree 4 := .split 2 50 node464 node464

private def node536 : MidTree 4 := .split 2 50 node467 node467

private def node537 : MidTree 4 := .split 3 10 node535 node536

private def node538 : MidTree 4 := .split 1 30 node360 node537

private def node539 : MidTree 4 := .split 2 54 node464 node494

private def node540 : MidTree 4 := .split 2 54 node467 node496

private def node541 : MidTree 4 := .split 3 10 node539 node540

private def node542 : MidTree 4 := .split 1 30 node360 node541

private def node543 : MidTree 4 := .split 2 52 node538 node542

private def node544 : MidTree 4 := .split 3 6 node534 node543

private def node545 : MidTree 4 := .split 2 47 node525 node544

private def node546 : MidTree 4 := .midState node545

private def node547 : MidTree 4 := .split 0 31 node265 node546

private def node548 : MidTree 4 := .split 0 31 node255 node546

private def node549 : MidTree 4 := .split 3 6 node547 node548

private def node550 : MidTree 4 := .split 2 47 node506 node549

private def node551 : MidTree 4 := .split 0 26 node255 node550

private def node552 : MidTree 4 := .ask 19 ![.empty, .empty, node183, node17]

private def node553 : MidTree 4 := .endState node552

private def node554 : MidTree 4 := .split 0 29 node179 node179

private def node555 : MidTree 4 := .split 1 30 node554 node554

private def node556 : MidTree 4 := .split 3 34 node555 node0

private def node557 : MidTree 4 := .split 3 22 node13 node556

private def node558 : MidTree 4 := .endState node557

private def node559 : MidTree 4 := .ask 19 ![.empty, .empty, node558, node17]

private def node560 : MidTree 4 := .endState node559

private def node561 : MidTree 4 := .split 0 31 node560 node503

private def node562 : MidTree 4 := .split 2 35 node2 node444

private def node563 : MidTree 4 := .split 2 49 node472 node499

private def node564 : MidTree 4 := .split 2 42 node562 node563

private def node565 : MidTree 4 := .midState node564

private def node566 : MidTree 4 := .split 0 31 node553 node565

private def node567 : MidTree 4 := .split 3 19 node561 node566

private def node568 : MidTree 4 := .split 0 31 node560 node546

private def node569 : MidTree 4 := .split 2 47 node524 node543

private def node570 : MidTree 4 := .midState node569

private def node571 : MidTree 4 := .split 0 31 node553 node570

private def node572 : MidTree 4 := .split 3 19 node568 node571

private def node573 : MidTree 4 := .split 2 47 node567 node572

private def node574 : MidTree 4 := .split 0 26 node553 node573

private def node575 : MidTree 4 := .split 3 12 node551 node574

private def node576 : MidTree 4 := .split 2 38 node14 node575

private def node577 : MidTree 4 := .split 0 17 node251 node576

private def node578 : MidTree 4 := .askAt 1 15 ![node185, node577, node14, .empty]

private def node579 : MidTree 4 := .endState node578

private def node580 : MidTree 4 := .ask 0 ![node178, .empty, .empty, node579]

private def node581 : MidTree 4 := .split 1 28 node38 node580

private def node582 : MidTree 4 := .ask 13 ![.empty, .empty, node9, node17]

private def node583 : MidTree 4 := .endState node582

private def node584 : MidTree 4 := .ask 17 ![.empty, node583, node9, node17]

private def node585 : MidTree 4 := .endState node584

private def node586 : MidTree 4 := .ask 19 ![node585, .empty, .empty, node17]

private def node587 : MidTree 4 := .endState node256

private def node588 : MidTree 4 := .ask 15 ![.empty, node182, node587, node17]

private def node589 : MidTree 4 := .endState node588

private def node590 : MidTree 4 := .split 1 22 node256 node256

private def node591 : MidTree 4 := .split 0 30 node590 node590

private def node592 : MidTree 4 := .split 0 30 node256 node256

private def node593 : MidTree 4 := .split 1 27 node591 node592

private def node594 : MidTree 4 := .split 3 32 node593 node0

private def node595 : MidTree 4 := .split 3 21 node13 node594

private def node596 : MidTree 4 := .endState node595

private def node597 : MidTree 4 := .ask 19 ![.empty, .empty, node596, node17]

private def node598 : MidTree 4 := .midState node597

private def node599 : MidTree 4 := .askAt 1 13 ![node589, node598, .empty, node17]

private def node600 : MidTree 4 := .askAt 1 19 ![.empty, node477, .empty, .empty]

private def node601 : MidTree 4 := .split 0 31 node599 node600

private def node602 : MidTree 4 := .ask 15 ![.empty, node182, node180, node17]

private def node603 : MidTree 4 := .endState node602

private def node604 : MidTree 4 := .split 0 30 node141 node141

private def node605 : MidTree 4 := .split 1 27 node604 node604

private def node606 : MidTree 4 := .split 3 35 node605 node0

private def node607 : MidTree 4 := .split 3 23 node13 node606

private def node608 : MidTree 4 := .endState node607

private def node609 : MidTree 4 := .ask 19 ![.empty, .empty, node608, node17]

private def node610 : MidTree 4 := .midState node609

private def node611 : MidTree 4 := .askAt 1 13 ![node603, node610, .empty, node17]

private def node612 : MidTree 4 := .split 0 31 node611 node600

private def node613 : MidTree 4 := .split 3 3 node601 node612

private def node614 : MidTree 4 := .ask 13 ![node603, .empty, .empty, node17]

private def node615 : MidTree 4 := .split 1 35 node613 node614

private def node616 : MidTree 4 := .ask 19 ![.empty, node583, node180, node17]

private def node617 : MidTree 4 := .endState node616

private def node618 : MidTree 4 := .ask 17 ![node617, node583, .empty, .empty]

private def node619 : MidTree 4 := .split 0 34 node615 node618

private def node620 : MidTree 4 := .askAt 1 13 ![node603, node431, .empty, node17]

private def node621 : MidTree 4 := .askAt 1 19 ![.empty, node477, .empty, node17]

private def node622 : MidTree 4 := .split 0 31 node620 node621

private def node623 : MidTree 4 := .split 1 35 node622 node614

private def node624 : MidTree 4 := .ask 17 ![node617, node583, .empty, node17]

private def node625 : MidTree 4 := .split 0 34 node623 node624

private def node626 : MidTree 4 := .split 3 7 node619 node625

private def node627 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node628 : MidTree 4 := .split 0 29 node627 node24

private def node629 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, .empty]

private def node630 : MidTree 4 := .split 1 46 node628 node629

private def node631 : MidTree 4 := .split 0 31 node630 node24

private def node632 : MidTree 4 := .split 3 3 node631 node631

private def node633 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node634 : MidTree 4 := .split 1 49 node632 node633

private def node635 : MidTree 4 := .split 0 34 node634 node24

private def node636 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node17]

private def node637 : MidTree 4 := .split 0 29 node636 node24

private def node638 : MidTree 4 := .split 3 11 node637 node637

private def node639 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, node17]

private def node640 : MidTree 4 := .split 1 46 node638 node639

private def node641 : MidTree 4 := .split 0 31 node640 node24

private def node642 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node17]

private def node643 : MidTree 4 := .split 1 49 node641 node642

private def node644 : MidTree 4 := .split 0 34 node643 node24

private def node645 : MidTree 4 := .split 3 7 node635 node644

private def node646 : MidTree 4 := .split 1 42 node626 node645

private def node647 : MidTree 4 := .ask 17 ![.empty, .empty, node180, node17]

private def node648 : MidTree 4 := .endState node647

private def node649 : MidTree 4 := .ask 13 ![.empty, node648, .empty, node17]

private def node650 : MidTree 4 := .split 0 41 node646 node649

private def node651 : MidTree 4 := .midState node181

private def node652 : MidTree 4 := .askAt 1 13 ![node603, node651, .empty, node17]

private def node653 : MidTree 4 := .split 0 31 node652 node621

private def node654 : MidTree 4 := .split 3 21 node653 node653

private def node655 : MidTree 4 := .split 1 35 node654 node614

private def node656 : MidTree 4 := .split 0 34 node655 node624

private def node657 : MidTree 4 := .split 3 18 node637 node637

private def node658 : MidTree 4 := .split 1 46 node657 node639

private def node659 : MidTree 4 := .split 0 31 node658 node24

private def node660 : MidTree 4 := .split 1 49 node659 node642

private def node661 : MidTree 4 := .split 3 25 node637 node0

private def node662 : MidTree 4 := .split 1 46 node661 node639

private def node663 : MidTree 4 := .split 0 31 node662 node24

private def node664 : MidTree 4 := .split 1 49 node663 node642

private def node665 : MidTree 4 := .split 3 21 node660 node664

private def node666 : MidTree 4 := .split 0 34 node665 node24

private def node667 : MidTree 4 := .split 1 42 node656 node666

private def node668 : MidTree 4 := .split 0 41 node667 node649

private def node669 : MidTree 4 := .split 3 14 node650 node668

private def node670 : MidTree 4 := .split 1 28 node586 node669

private def node671 : MidTree 4 := .split 0 27 node581 node670

private def node672 : MidTree 4 := .ask 0 ![node178, .empty, .empty, .empty]

private def node673 : MidTree 4 := .split 1 28 node38 node672

private def node674 : MidTree 4 := .split 0 27 node673 node0

private def node675 : MidTree 4 := .split 3 28 node671 node674

private def node676 : MidTree 4 := .endState node675

private def node677 : MidTree 4 := .ask 14 ![node9, .empty, .empty, node14]

private def node678 : MidTree 4 := .endState node677

private def node679 : MidTree 4 := .ask 2 ![node7, .empty, node678, .empty]

private def node680 : MidTree 4 := .endState node679

private def node681 : MidTree 4 := .split 1 28 node71 node71

private def node682 : MidTree 4 := .endState node681

private def node683 : MidTree 4 := .midState node8

private def node684 : MidTree 4 := .split 2 29 node8 node179

private def node685 : MidTree 4 := .split 3 34 node684 node0

private def node686 : MidTree 4 := .split 3 22 node13 node685

private def node687 : MidTree 4 := .midState node686

private def node688 : MidTree 4 := .askAt 2 4 ![node687, .empty, .empty, node65]

private def node689 : MidTree 4 := .midState node688

private def node690 : MidTree 4 := .split 2 35 node3 node689

private def node691 : MidTree 4 := .split 1 22 node8 node8

private def node692 : MidTree 4 := .split 1 22 node179 node179

private def node693 : MidTree 4 := .split 2 29 node691 node692

private def node694 : MidTree 4 := .split 3 34 node693 node0

private def node695 : MidTree 4 := .split 3 22 node13 node694

private def node696 : MidTree 4 := .midState node695

private def node697 : MidTree 4 := .askAt 2 4 ![node696, .empty, .empty, node65]

private def node698 : MidTree 4 := .midState node697

private def node699 : MidTree 4 := .split 2 35 node3 node698

private def node700 : MidTree 4 := .split 1 18 node690 node699

private def node701 : MidTree 4 := .midState node61

private def node702 : MidTree 4 := .askAt 2 4 ![node701, .empty, .empty, node65]

private def node703 : MidTree 4 := .midState node702

private def node704 : MidTree 4 := .split 2 35 node3 node703

private def node705 : MidTree 4 := .split 1 18 node704 node704

private def node706 : MidTree 4 := .split 3 21 node700 node705

private def node707 : MidTree 4 := .split 1 24 node684 node684

private def node708 : MidTree 4 := .split 3 34 node707 node0

private def node709 : MidTree 4 := .split 3 22 node13 node708

private def node710 : MidTree 4 := .midState node709

private def node711 : MidTree 4 := .askAt 2 4 ![node710, .empty, .empty, node65]

private def node712 : MidTree 4 := .midState node711

private def node713 : MidTree 4 := .split 2 35 node3 node712

private def node714 : MidTree 4 := .split 1 28 node684 node684

private def node715 : MidTree 4 := .split 3 34 node714 node0

private def node716 : MidTree 4 := .split 3 22 node13 node715

private def node717 : MidTree 4 := .midState node716

private def node718 : MidTree 4 := .askAt 2 4 ![node717, .empty, .empty, node65]

private def node719 : MidTree 4 := .midState node718

private def node720 : MidTree 4 := .split 2 35 node3 node719

private def node721 : MidTree 4 := .split 1 26 node713 node720

private def node722 : MidTree 4 := .split 1 26 node704 node704

private def node723 : MidTree 4 := .split 3 21 node721 node722

private def node724 : MidTree 4 := .split 1 22 node706 node723

private def node725 : MidTree 4 := .split 2 31 node3 node724

private def node726 : MidTree 4 := .split 3 14 node67 node725

private def node727 : MidTree 4 := .split 1 32 node684 node684

private def node728 : MidTree 4 := .split 3 34 node727 node0

private def node729 : MidTree 4 := .split 3 22 node13 node728

private def node730 : MidTree 4 := .midState node729

private def node731 : MidTree 4 := .askAt 2 4 ![node730, .empty, .empty, node65]

private def node732 : MidTree 4 := .midState node731

private def node733 : MidTree 4 := .split 2 35 node3 node732

private def node734 : MidTree 4 := .split 1 36 node684 node684

private def node735 : MidTree 4 := .split 3 34 node734 node0

private def node736 : MidTree 4 := .split 3 22 node13 node735

private def node737 : MidTree 4 := .midState node736

private def node738 : MidTree 4 := .askAt 2 4 ![node737, .empty, .empty, node65]

private def node739 : MidTree 4 := .midState node738

private def node740 : MidTree 4 := .split 2 35 node3 node739

private def node741 : MidTree 4 := .split 1 34 node733 node740

private def node742 : MidTree 4 := .split 1 34 node704 node704

private def node743 : MidTree 4 := .split 3 21 node741 node742

private def node744 : MidTree 4 := .split 1 38 node8 node8

private def node745 : MidTree 4 := .split 1 38 node179 node179

private def node746 : MidTree 4 := .split 2 29 node744 node745

private def node747 : MidTree 4 := .split 3 34 node746 node0

private def node748 : MidTree 4 := .split 3 22 node13 node747

private def node749 : MidTree 4 := .midState node748

private def node750 : MidTree 4 := .askAt 2 4 ![node749, .empty, .empty, node65]

private def node751 : MidTree 4 := .midState node750

private def node752 : MidTree 4 := .split 2 35 node3 node751

private def node753 : MidTree 4 := .split 3 21 node752 node704

private def node754 : MidTree 4 := .split 1 38 node743 node753

private def node755 : MidTree 4 := .split 2 31 node3 node754

private def node756 : MidTree 4 := .split 3 14 node67 node755

private def node757 : MidTree 4 := .split 1 30 node726 node756

private def node758 : MidTree 4 := .split 2 22 node3 node757

private def node759 : MidTree 4 := .split 3 28 node758 node17

private def node760 : MidTree 4 := .askAt 1 2 ![node759, .empty, .empty, node65]

private def node761 : MidTree 4 := .endState node760

private def node762 : MidTree 4 := .endState node12

private def node763 : MidTree 4 := .midState node71

private def node764 : MidTree 4 := .askAt 1 3 ![node763, .empty, .empty, node65]

private def node765 : MidTree 4 := .split 2 27 node764 node68

private def node766 : MidTree 4 := .split 1 30 node765 node765

private def node767 : MidTree 4 := .split 3 27 node2 node766

private def node768 : MidTree 4 := .split 0 4 node767 node305

private def node769 : MidTree 4 := .split 3 29 node13 node84

private def node770 : MidTree 4 := .split 1 28 node769 node769

private def node771 : MidTree 4 := .split 2 33 node770 node88

private def node772 : MidTree 4 := .split 3 38 node40 node40

private def node773 : MidTree 4 := .split 3 38 node40 node92

private def node774 : MidTree 4 := .split 2 30 node772 node773

private def node775 : MidTree 4 := .split 1 27 node774 node774

private def node776 : MidTree 4 := .split 3 38 node96 node92

private def node777 : MidTree 4 := .split 1 27 node776 node776

private def node778 : MidTree 4 := .split 2 33 node775 node777

private def node779 : MidTree 4 := .midState node778

private def node780 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node779]

private def node781 : MidTree 4 := .split 2 32 node90 node780

private def node782 : MidTree 4 := .split 3 29 node13 node781

private def node783 : MidTree 4 := .split 1 29 node774 node774

private def node784 : MidTree 4 := .split 1 29 node776 node776

private def node785 : MidTree 4 := .split 2 33 node783 node784

private def node786 : MidTree 4 := .midState node785

private def node787 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node786]

private def node788 : MidTree 4 := .split 2 32 node90 node787

private def node789 : MidTree 4 := .split 3 29 node13 node788

private def node790 : MidTree 4 := .split 1 28 node782 node789

private def node791 : MidTree 4 := .split 2 33 node790 node112

private def node792 : MidTree 4 := .split 0 2 node771 node791

private def node793 : MidTree 4 := .split 3 29 node13 node116

private def node794 : MidTree 4 := .split 2 33 node793 node88

private def node795 : MidTree 4 := .split 1 31 node774 node774

private def node796 : MidTree 4 := .split 1 31 node776 node776

private def node797 : MidTree 4 := .split 2 33 node795 node796

private def node798 : MidTree 4 := .midState node797

private def node799 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node798]

private def node800 : MidTree 4 := .split 2 32 node90 node799

private def node801 : MidTree 4 := .split 1 33 node774 node774

private def node802 : MidTree 4 := .split 1 33 node776 node776

private def node803 : MidTree 4 := .split 2 33 node801 node802

private def node804 : MidTree 4 := .midState node803

private def node805 : MidTree 4 := .askAt 2 26 ![.empty, .empty, .empty, node804]

private def node806 : MidTree 4 := .split 2 32 node90 node805

private def node807 : MidTree 4 := .split 1 32 node800 node806

private def node808 : MidTree 4 := .split 3 29 node13 node807

private def node809 : MidTree 4 := .split 2 33 node808 node112

private def node810 : MidTree 4 := .split 0 2 node794 node809

private def node811 : MidTree 4 := .split 1 30 node792 node810

private def node812 : MidTree 4 := .split 3 27 node2 node811

private def node813 : MidTree 4 := .split 0 4 node812 node305

private def node814 : MidTree 4 := .split 2 30 node768 node813

private def node815 : MidTree 4 := .split 2 26 node285 node276

private def node816 : MidTree 4 := .split 3 34 node815 node0

private def node817 : MidTree 4 := .midState node816

private def node818 : MidTree 4 := .askAt 1 3 ![node817, .empty, .empty, .empty]

private def node819 : MidTree 4 := .split 2 27 node818 node68

private def node820 : MidTree 4 := .split 1 30 node819 node819

private def node821 : MidTree 4 := .split 3 35 node820 node77

private def node822 : MidTree 4 := .split 0 4 node821 node0

private def node823 : MidTree 4 := .split 3 33 node102 node39

private def node824 : MidTree 4 := .split 3 33 node108 node39

private def node825 : MidTree 4 := .split 1 28 node823 node824

private def node826 : MidTree 4 := .split 2 33 node825 node112

private def node827 : MidTree 4 := .split 0 2 node86 node826

private def node828 : MidTree 4 := .split 0 2 node86 node133

private def node829 : MidTree 4 := .split 1 30 node827 node828

private def node830 : MidTree 4 := .split 3 35 node829 node39

private def node831 : MidTree 4 := .split 0 4 node830 node0

private def node832 : MidTree 4 := .split 2 30 node822 node831

private def node833 : MidTree 4 := .split 3 31 node814 node832

private def node834 : MidTree 4 := .split 0 13 node305 node305

private def node835 : MidTree 4 := .split 2 30 node834 node834

private def node836 : MidTree 4 := .split 3 31 node835 node0

private def node837 : MidTree 4 := .split 0 8 node833 node836

private def node838 : MidTree 4 := .split 3 22 node2 node837

private def node839 : MidTree 4 := .midState node838

private def node840 : MidTree 4 := .split 2 36 node3 node839

private def node841 : MidTree 4 := .split 0 16 node305 node305

private def node842 : MidTree 4 := .split 2 18 node841 node841

private def node843 : MidTree 4 := .split 3 31 node842 node0

private def node844 : MidTree 4 := .split 0 26 node305 node305

private def node845 : MidTree 4 := .split 2 18 node844 node844

private def node846 : MidTree 4 := .split 3 31 node845 node0

private def node847 : MidTree 4 := .split 0 21 node843 node846

private def node848 : MidTree 4 := .split 2 30 node305 node305

private def node849 : MidTree 4 := .split 0 16 node848 node848

private def node850 : MidTree 4 := .split 3 31 node849 node0

private def node851 : MidTree 4 := .split 2 30 node844 node844

private def node852 : MidTree 4 := .split 3 31 node851 node0

private def node853 : MidTree 4 := .split 0 21 node850 node852

private def node854 : MidTree 4 := .split 2 24 node847 node853

private def node855 : MidTree 4 := .split 3 22 node2 node854

private def node856 : MidTree 4 := .midState node855

private def node857 : MidTree 4 := .split 0 13 node840 node856

private def node858 : MidTree 4 := .split 2 24 node762 node857

private def node859 : MidTree 4 := .split 2 5 node305 node305

private def node860 : MidTree 4 := .split 0 32 node859 node859

private def node861 : MidTree 4 := .split 3 31 node860 node0

private def node862 : MidTree 4 := .split 2 14 node305 node305

private def node863 : MidTree 4 := .split 0 32 node862 node862

private def node864 : MidTree 4 := .split 3 31 node863 node0

private def node865 : MidTree 4 := .split 2 9 node861 node864

private def node866 : MidTree 4 := .split 2 5 node256 node256

private def node867 : MidTree 4 := .split 0 48 node859 node866

private def node868 : MidTree 4 := .split 3 31 node867 node0

private def node869 : MidTree 4 := .split 2 14 node256 node256

private def node870 : MidTree 4 := .split 0 48 node862 node869

private def node871 : MidTree 4 := .split 3 31 node870 node0

private def node872 : MidTree 4 := .split 2 9 node868 node871

private def node873 : MidTree 4 := .split 0 40 node865 node872

private def node874 : MidTree 4 := .split 3 22 node13 node873

private def node875 : MidTree 4 := .split 2 23 node305 node305

private def node876 : MidTree 4 := .split 0 32 node875 node875

private def node877 : MidTree 4 := .split 3 31 node876 node0

private def node878 : MidTree 4 := .split 0 32 node305 node305

private def node879 : MidTree 4 := .split 3 31 node878 node0

private def node880 : MidTree 4 := .split 2 27 node877 node879

private def node881 : MidTree 4 := .split 2 23 node256 node256

private def node882 : MidTree 4 := .split 0 48 node875 node881

private def node883 : MidTree 4 := .split 3 31 node882 node0

private def node884 : MidTree 4 := .split 0 48 node305 node256

private def node885 : MidTree 4 := .split 3 31 node884 node0

private def node886 : MidTree 4 := .split 2 27 node883 node885

private def node887 : MidTree 4 := .split 0 40 node880 node886

private def node888 : MidTree 4 := .split 3 22 node13 node887

private def node889 : MidTree 4 := .split 2 18 node874 node888

private def node890 : MidTree 4 := .midState node889

private def node891 : MidTree 4 := .split 0 27 node858 node890

private def node892 : MidTree 4 := .askAt 2 11 ![node683, .empty, node761, node891]

private def node893 : MidTree 4 := .endState node892

private def node894 : MidTree 4 := .ask 15 ![node682, node893, .empty, node14]

private def node895 : MidTree 4 := .endState node894

private def node896 : MidTree 4 := .ask 6 ![node17, node680, node895, .empty]

private def node897 : MidTree 4 := .endState node896

private def node898 : MidTree 4 := .ask 28 ![.empty, .empty, node676, node897]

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
private theorem piece0 : checked node38 6 none ![(0,27),(1,28),(56,56),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node13 3 none ![(0,7),(30,30),(3,29),(0,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node58 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(38,38),(0,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node13 2 none ![(0,9),(27,33),(25,35),(21,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node79 2 none ![(0,9),(27,33),(25,30),(31,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node89 2 none ![(0,2),(27,30),(31,35),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node102 2 none ![(3,4),(27,28),(31,33),(31,33)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node108 2 none ![(3,4),(29,30),(31,33),(31,33)] := by decide

private theorem piece8 : checked node109 2 none ![(3,4),(27,30),(31,33),(31,33)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece9 : checked node39 2 none ![(3,4),(27,30),(31,33),(34,35)] := by decide

private theorem piece10 : checked node110 2 none ![(3,4),(27,30),(31,33),(31,35)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece11 : checked node112 2 none ![(3,4),(27,30),(34,35),(31,35)] := by decide

private theorem piece12 : checked node113 2 none ![(3,4),(27,30),(31,35),(31,35)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

private theorem piece13 : checked node114 2 none ![(0,4),(27,30),(31,35),(31,35)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece14 : checked node118 2 none ![(0,2),(31,33),(31,35),(31,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node124 2 none ![(3,4),(31,32),(31,33),(31,33)] := by decide

set_option maxHeartbeats 0 in
private theorem piece16 : checked node130 2 none ![(3,4),(33,33),(31,33),(31,33)] := by decide

private theorem piece17 : checked node131 2 none ![(3,4),(31,33),(31,33),(31,33)] := splitPiece (transfer piece15 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece18 : checked node39 2 none ![(3,4),(31,33),(31,33),(34,35)] := by decide

private theorem piece19 : checked node132 2 none ![(3,4),(31,33),(31,33),(31,35)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece20 : checked node112 2 none ![(3,4),(31,33),(34,35),(31,35)] := by decide

private theorem piece21 : checked node133 2 none ![(3,4),(31,33),(31,35),(31,35)] := splitPiece (transfer piece19 (by decide) (by decide)) (transfer piece20 (by decide) (by decide))

private theorem piece22 : checked node134 2 none ![(0,4),(31,33),(31,35),(31,35)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

private theorem piece23 : checked node135 2 none ![(0,4),(27,33),(31,35),(31,35)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece22 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece24 : checked node39 2 none ![(0,4),(27,33),(31,35),(36,39)] := by decide

private theorem piece25 : checked node136 2 none ![(0,4),(27,33),(31,35),(31,39)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece26 : checked node0 2 none ![(5,9),(27,33),(31,35),(31,39)] := by decide

private theorem piece27 : checked node137 2 none ![(0,9),(27,33),(31,35),(31,39)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node138 2 none ![(0,9),(27,33),(25,35),(31,39)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node139 2 none ![(0,9),(27,33),(25,35),(21,39)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

private theorem piece30 : checked node140 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(13,23),(38,38)] := midPiece (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node165 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(24,34),(38,38)] := by decide

private theorem piece32 : checked node166 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(13,34),(38,38)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node170 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(35,56),(38,38)] := by decide

private theorem piece34 : checked node171 2 (some (2,![(0,9),(27,33),(25,56),(0,39)])) ![(0,11),(23,37),(13,56),(38,38)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node172 3 none ![(0,7),(30,30),(30,56),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece34 (by decide) (by decide)

private theorem piece36 : checked node173 3 none ![(0,7),(30,30),(3,56),(0,29)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

private theorem piece37 : checked node174 3 (some (0,![(0,7),(7,55),(9,56),(0,21)])) ![(0,7),(30,30),(3,56),(0,29)] := endPiece (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node14 3 (some (0,![(0,7),(7,55),(9,56),(0,21)])) ![(0,7),(5,55),(30,30),(0,29)] := by decide

private theorem piece39 : checked node175 4 none ![(0,3),(13,55),(21,56),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece37 (by decide) (by decide)
  · exact transfer piece38 (by decide) (by decide)
  · trivial

private theorem piece40 : checked node176 4 (some (0,![(0,3),(15,55),(27,56),(0,56)])) ![(0,3),(13,55),(21,56),(4,4)] := endPiece (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node177 5 none ![(0,0),(21,55),(39,56),(0,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece40 (by decide) (by decide)

private theorem piece42 : checked node178 5 (some (0,![(0,31),(23,55),(45,56),(0,45)])) ![(0,0),(21,55),(39,56),(0,53)] := endPiece (transfer piece41 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece43 : checked node185 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(30,30),(13,55),(21,56),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece44 : checked node13 4 none ![(0,17),(30,30),(21,38),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece45 : checked node202 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,21),(23,37),(38,38),(0,51)] := by decide

set_option maxHeartbeats 0 in
private theorem piece46 : checked node222 3 none ![(0,11),(25,35),(27,35),(29,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece47 : checked node239 3 none ![(0,11),(25,35),(27,35),(37,43)] := by decide

private theorem piece48 : checked node240 3 none ![(0,11),(25,35),(27,35),(29,43)] := splitPiece (transfer piece46 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

private theorem piece49 : checked node241 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,10),(23,37),(21,29),(38,38)] := midPiece (transfer piece48 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece50 : checked node242 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,10),(23,37),(30,38),(38,38)] := by decide

private theorem piece51 : checked node243 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,10),(23,37),(21,38),(38,38)] := splitPiece (transfer piece49 (by decide) (by decide)) (transfer piece50 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece52 : checked node17 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(11,21),(23,37),(21,38),(38,38)] := by decide

private theorem piece53 : checked node244 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,21),(23,37),(21,38),(38,38)] := splitPiece (transfer piece51 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node247 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,21),(23,37),(39,56),(38,38)] := by decide

private theorem piece55 : checked node248 3 (some (0,![(0,21),(25,35),(27,56),(0,43)])) ![(0,21),(23,37),(21,56),(38,38)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node249 4 none ![(0,17),(30,30),(39,56),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece45 (by decide) (by decide)
  · exact transfer piece55 (by decide) (by decide)

private theorem piece57 : checked node250 4 none ![(0,17),(30,30),(21,56),(0,25)] := splitPiece (transfer piece44 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

private theorem piece58 : checked node251 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(0,17),(30,30),(21,56),(0,25)] := endPiece (transfer piece57 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece59 : checked node14 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,35),(30,30),(21,38),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece60 : checked node255 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,26),(30,30),(39,56),(0,12)] := by decide

set_option maxHeartbeats 0 in
private theorem piece61 : checked node265 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(39,47),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece62 : checked node2 4 none ![(31,33),(27,33),(29,35),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node275 4 none ![(31,33),(27,30),(36,42),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node13 4 none ![(31,33),(31,33),(36,37),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece65 : checked node296 4 none ![(31,33),(31,33),(38,39),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece66 : checked node314 4 none ![(31,33),(31,33),(38,39),(2,3)] := by decide

private theorem piece67 : checked node315 4 none ![(31,33),(31,33),(38,39),(0,3)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node316 4 none ![(31,33),(31,33),(36,39),(0,3)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node13 4 none ![(31,33),(31,33),(36,37),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node334 4 none ![(31,32),(31,33),(38,39),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece71 : checked node351 4 none ![(33,33),(31,33),(38,39),(4,6)] := by decide

private theorem piece72 : checked node352 4 none ![(31,33),(31,33),(38,39),(4,6)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node353 4 none ![(31,33),(31,33),(36,39),(4,6)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem piece74 : checked node354 4 none ![(31,33),(31,33),(36,39),(0,6)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece75 : checked node296 4 none ![(31,33),(31,33),(40,42),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece76 : checked node314 4 none ![(31,33),(31,33),(40,42),(2,3)] := by decide

private theorem piece77 : checked node315 4 none ![(31,33),(31,33),(40,42),(0,3)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece78 : checked node334 4 none ![(31,32),(31,33),(40,42),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece79 : checked node351 4 none ![(33,33),(31,33),(40,42),(4,6)] := by decide

private theorem piece80 : checked node352 4 none ![(31,33),(31,33),(40,42),(4,6)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece79 (by decide) (by decide))

private theorem piece81 : checked node355 4 none ![(31,33),(31,33),(40,42),(0,6)] := splitPiece (transfer piece77 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

private theorem piece82 : checked node356 4 none ![(31,33),(31,33),(36,42),(0,6)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece81 (by decide) (by decide))

private theorem piece83 : checked node357 4 none ![(31,33),(27,33),(36,42),(0,6)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece84 : checked node360 4 none ![(31,33),(27,30),(36,42),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece85 : checked node13 4 none ![(31,33),(31,33),(36,37),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece86 : checked node383 4 none ![(31,33),(31,33),(38,39),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece87 : checked node404 4 none ![(31,32),(31,33),(38,39),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece88 : checked node425 4 none ![(33,33),(31,33),(38,39),(9,10)] := by decide

private theorem piece89 : checked node426 4 none ![(31,33),(31,33),(38,39),(9,10)] := splitPiece (transfer piece87 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

private theorem piece90 : checked node427 4 none ![(31,33),(31,33),(38,39),(7,10)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece89 (by decide) (by decide))

private theorem piece91 : checked node428 4 none ![(31,33),(31,33),(36,39),(7,10)] := splitPiece (transfer piece85 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node440 4 none ![(31,33),(31,33),(36,39),(11,13)] := by decide

private theorem piece93 : checked node441 4 none ![(31,33),(31,33),(36,39),(7,13)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece94 : checked node383 4 none ![(31,33),(31,33),(40,42),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece95 : checked node404 4 none ![(31,32),(31,33),(40,42),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece96 : checked node425 4 none ![(33,33),(31,33),(40,42),(9,10)] := by decide

private theorem piece97 : checked node426 4 none ![(31,33),(31,33),(40,42),(9,10)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node427 4 none ![(31,33),(31,33),(40,42),(7,10)] := splitPiece (transfer piece94 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece99 : checked node439 4 none ![(31,33),(31,33),(40,42),(11,13)] := by decide

private theorem piece100 : checked node442 4 none ![(31,33),(31,33),(40,42),(7,13)] := splitPiece (transfer piece98 (by decide) (by decide)) (transfer piece99 (by decide) (by decide))

private theorem piece101 : checked node443 4 none ![(31,33),(31,33),(36,42),(7,13)] := splitPiece (transfer piece93 (by decide) (by decide)) (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node444 4 none ![(31,33),(27,33),(36,42),(7,13)] := splitPiece (transfer piece84 (by decide) (by decide)) (transfer piece101 (by decide) (by decide))

private theorem piece103 : checked node445 4 none ![(31,33),(27,33),(36,42),(0,13)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node446 4 none ![(31,33),(27,33),(29,42),(0,13)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece105 : checked node275 4 none ![(31,33),(27,30),(43,49),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece106 : checked node296 4 none ![(31,33),(31,33),(43,44),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node314 4 none ![(31,33),(31,33),(43,44),(2,3)] := by decide

private theorem piece108 : checked node315 4 none ![(31,33),(31,33),(43,44),(0,3)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece107 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece109 : checked node448 4 none ![(31,33),(31,33),(45,46),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece110 : checked node450 4 none ![(31,33),(31,33),(45,46),(2,3)] := by decide

private theorem piece111 : checked node451 4 none ![(31,33),(31,33),(45,46),(0,3)] := splitPiece (transfer piece109 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node452 4 none ![(31,33),(31,33),(43,46),(0,3)] := splitPiece (transfer piece108 (by decide) (by decide)) (transfer piece111 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece113 : checked node334 4 none ![(31,32),(31,33),(43,44),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece114 : checked node351 4 none ![(33,33),(31,33),(43,44),(4,6)] := by decide

private theorem piece115 : checked node352 4 none ![(31,33),(31,33),(43,44),(4,6)] := splitPiece (transfer piece113 (by decide) (by decide)) (transfer piece114 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece116 : checked node454 4 none ![(31,33),(31,33),(45,46),(4,6)] := by decide

private theorem piece117 : checked node455 4 none ![(31,33),(31,33),(43,46),(4,6)] := splitPiece (transfer piece115 (by decide) (by decide)) (transfer piece116 (by decide) (by decide))

private theorem piece118 : checked node456 4 none ![(31,33),(31,33),(43,46),(0,6)] := splitPiece (transfer piece112 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece119 : checked node448 4 none ![(31,33),(31,33),(47,49),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece120 : checked node450 4 none ![(31,33),(31,33),(47,49),(2,3)] := by decide

private theorem piece121 : checked node451 4 none ![(31,33),(31,33),(47,49),(0,3)] := splitPiece (transfer piece119 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece122 : checked node454 4 none ![(31,33),(31,33),(47,49),(4,6)] := by decide

private theorem piece123 : checked node457 4 none ![(31,33),(31,33),(47,49),(0,6)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece122 (by decide) (by decide))

private theorem piece124 : checked node458 4 none ![(31,33),(31,33),(43,49),(0,6)] := splitPiece (transfer piece118 (by decide) (by decide)) (transfer piece123 (by decide) (by decide))

private theorem piece125 : checked node459 4 none ![(31,33),(27,33),(43,49),(0,6)] := splitPiece (transfer piece105 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece126 : checked node360 4 none ![(31,33),(27,30),(43,49),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece127 : checked node383 4 none ![(31,33),(31,33),(43,44),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece128 : checked node404 4 none ![(31,32),(31,33),(43,44),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece129 : checked node425 4 none ![(33,33),(31,33),(43,44),(9,10)] := by decide

private theorem piece130 : checked node426 4 none ![(31,33),(31,33),(43,44),(9,10)] := splitPiece (transfer piece128 (by decide) (by decide)) (transfer piece129 (by decide) (by decide))

private theorem piece131 : checked node427 4 none ![(31,33),(31,33),(43,44),(7,10)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece130 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece132 : checked node461 4 none ![(31,33),(31,33),(45,46),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece133 : checked node462 4 none ![(31,32),(31,33),(45,46),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece134 : checked node425 4 none ![(33,33),(31,33),(45,46),(9,10)] := by decide

private theorem piece135 : checked node463 4 none ![(31,33),(31,33),(45,46),(9,10)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node464 4 none ![(31,33),(31,33),(45,46),(7,10)] := splitPiece (transfer piece132 (by decide) (by decide)) (transfer piece135 (by decide) (by decide))

private theorem piece137 : checked node465 4 none ![(31,33),(31,33),(43,46),(7,10)] := splitPiece (transfer piece131 (by decide) (by decide)) (transfer piece136 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece138 : checked node468 4 none ![(31,33),(31,33),(43,46),(11,13)] := by decide

private theorem piece139 : checked node469 4 none ![(31,33),(31,33),(43,46),(7,13)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece138 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece140 : checked node461 4 none ![(31,33),(31,33),(47,49),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node462 4 none ![(31,32),(31,33),(47,49),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node425 4 none ![(33,33),(31,33),(47,49),(9,10)] := by decide

private theorem piece143 : checked node463 4 none ![(31,33),(31,33),(47,49),(9,10)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece142 (by decide) (by decide))

private theorem piece144 : checked node464 4 none ![(31,33),(31,33),(47,49),(7,10)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece145 : checked node467 4 none ![(31,33),(31,33),(47,49),(11,13)] := by decide

private theorem piece146 : checked node470 4 none ![(31,33),(31,33),(47,49),(7,13)] := splitPiece (transfer piece144 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

private theorem piece147 : checked node471 4 none ![(31,33),(31,33),(43,49),(7,13)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece146 (by decide) (by decide))

private theorem piece148 : checked node472 4 none ![(31,33),(27,33),(43,49),(7,13)] := splitPiece (transfer piece126 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

private theorem piece149 : checked node473 4 none ![(31,33),(27,33),(43,49),(0,13)] := splitPiece (transfer piece125 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece150 : checked node275 4 none ![(31,33),(27,30),(50,56),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece151 : checked node448 4 none ![(31,33),(31,33),(50,51),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece152 : checked node450 4 none ![(31,33),(31,33),(50,51),(2,3)] := by decide

private theorem piece153 : checked node451 4 none ![(31,33),(31,33),(50,51),(0,3)] := splitPiece (transfer piece151 (by decide) (by decide)) (transfer piece152 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece154 : checked node448 4 none ![(31,33),(31,33),(52,53),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece155 : checked node450 4 none ![(31,33),(31,33),(52,53),(2,3)] := by decide

private theorem piece156 : checked node451 4 none ![(31,33),(31,33),(52,53),(0,3)] := splitPiece (transfer piece154 (by decide) (by decide)) (transfer piece155 (by decide) (by decide))

private theorem piece157 : checked node474 4 none ![(31,33),(31,33),(50,53),(0,3)] := splitPiece (transfer piece153 (by decide) (by decide)) (transfer piece156 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece158 : checked node454 4 none ![(31,33),(31,33),(50,51),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece159 : checked node454 4 none ![(31,33),(31,33),(52,53),(4,6)] := by decide

private theorem piece160 : checked node475 4 none ![(31,33),(31,33),(50,53),(4,6)] := splitPiece (transfer piece158 (by decide) (by decide)) (transfer piece159 (by decide) (by decide))

private theorem piece161 : checked node476 4 none ![(31,33),(31,33),(50,53),(0,6)] := splitPiece (transfer piece157 (by decide) (by decide)) (transfer piece160 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece162 : checked node481 4 none ![(31,33),(31,33),(54,56),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece163 : checked node483 4 none ![(31,33),(31,33),(54,56),(4,6)] := by decide

private theorem piece164 : checked node484 4 none ![(31,33),(31,33),(54,56),(0,6)] := splitPiece (transfer piece162 (by decide) (by decide)) (transfer piece163 (by decide) (by decide))

private theorem piece165 : checked node485 4 none ![(31,33),(31,33),(50,56),(0,6)] := splitPiece (transfer piece161 (by decide) (by decide)) (transfer piece164 (by decide) (by decide))

private theorem piece166 : checked node486 4 none ![(31,33),(27,33),(50,56),(0,6)] := splitPiece (transfer piece150 (by decide) (by decide)) (transfer piece165 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece167 : checked node360 4 none ![(31,33),(27,30),(50,56),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece168 : checked node461 4 none ![(31,33),(31,33),(50,51),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece169 : checked node462 4 none ![(31,32),(31,33),(50,51),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece170 : checked node425 4 none ![(33,33),(31,33),(50,51),(9,10)] := by decide

private theorem piece171 : checked node463 4 none ![(31,33),(31,33),(50,51),(9,10)] := splitPiece (transfer piece169 (by decide) (by decide)) (transfer piece170 (by decide) (by decide))

private theorem piece172 : checked node464 4 none ![(31,33),(31,33),(50,51),(7,10)] := splitPiece (transfer piece168 (by decide) (by decide)) (transfer piece171 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece173 : checked node461 4 none ![(31,33),(31,33),(52,53),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece174 : checked node462 4 none ![(31,32),(31,33),(52,53),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece175 : checked node425 4 none ![(33,33),(31,33),(52,53),(9,10)] := by decide

private theorem piece176 : checked node463 4 none ![(31,33),(31,33),(52,53),(9,10)] := splitPiece (transfer piece174 (by decide) (by decide)) (transfer piece175 (by decide) (by decide))

private theorem piece177 : checked node464 4 none ![(31,33),(31,33),(52,53),(7,10)] := splitPiece (transfer piece173 (by decide) (by decide)) (transfer piece176 (by decide) (by decide))

private theorem piece178 : checked node487 4 none ![(31,33),(31,33),(50,53),(7,10)] := splitPiece (transfer piece172 (by decide) (by decide)) (transfer piece177 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece179 : checked node488 4 none ![(31,33),(31,33),(50,53),(11,13)] := by decide

private theorem piece180 : checked node489 4 none ![(31,33),(31,33),(50,53),(7,13)] := splitPiece (transfer piece178 (by decide) (by decide)) (transfer piece179 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece181 : checked node491 4 none ![(31,33),(31,33),(54,56),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece182 : checked node493 4 none ![(31,33),(31,33),(54,56),(9,10)] := by decide

private theorem piece183 : checked node494 4 none ![(31,33),(31,33),(54,56),(7,10)] := splitPiece (transfer piece181 (by decide) (by decide)) (transfer piece182 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece184 : checked node496 4 none ![(31,33),(31,33),(54,56),(11,13)] := by decide

private theorem piece185 : checked node497 4 none ![(31,33),(31,33),(54,56),(7,13)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece184 (by decide) (by decide))

private theorem piece186 : checked node498 4 none ![(31,33),(31,33),(50,56),(7,13)] := splitPiece (transfer piece180 (by decide) (by decide)) (transfer piece185 (by decide) (by decide))

private theorem piece187 : checked node499 4 none ![(31,33),(27,33),(50,56),(7,13)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece186 (by decide) (by decide))

private theorem piece188 : checked node500 4 none ![(31,33),(27,33),(50,56),(0,13)] := splitPiece (transfer piece166 (by decide) (by decide)) (transfer piece187 (by decide) (by decide))

private theorem piece189 : checked node501 4 none ![(31,33),(27,33),(43,56),(0,13)] := splitPiece (transfer piece149 (by decide) (by decide)) (transfer piece188 (by decide) (by decide))

private theorem piece190 : checked node502 4 none ![(31,33),(27,33),(29,56),(0,13)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece189 (by decide) (by decide))

private theorem piece191 : checked node503 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(39,47),(0,6)] := midPiece (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node504 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(0,6)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece191 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece193 : checked node255 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(39,47),(7,12)] := by decide

private theorem piece194 : checked node503 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(39,47),(7,12)] := midPiece (transfer piece190 (by decide) (by decide))

private theorem piece195 : checked node505 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(7,12)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece194 (by decide) (by decide))

private theorem piece196 : checked node506 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(0,12)] := splitPiece (transfer piece192 (by decide) (by decide)) (transfer piece195 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece197 : checked node265 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(48,56),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece198 : checked node275 4 none ![(31,33),(27,30),(39,43),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece199 : checked node296 4 none ![(31,33),(31,33),(39,41),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece200 : checked node314 4 none ![(31,33),(31,33),(39,41),(2,3)] := by decide

private theorem piece201 : checked node315 4 none ![(31,33),(31,33),(39,41),(0,3)] := splitPiece (transfer piece199 (by decide) (by decide)) (transfer piece200 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece202 : checked node296 4 none ![(31,33),(31,33),(42,43),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece203 : checked node314 4 none ![(31,33),(31,33),(42,43),(2,3)] := by decide

private theorem piece204 : checked node315 4 none ![(31,33),(31,33),(42,43),(0,3)] := splitPiece (transfer piece202 (by decide) (by decide)) (transfer piece203 (by decide) (by decide))

private theorem piece205 : checked node507 4 none ![(31,33),(31,33),(39,43),(0,3)] := splitPiece (transfer piece201 (by decide) (by decide)) (transfer piece204 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece206 : checked node334 4 none ![(31,32),(31,33),(39,41),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece207 : checked node351 4 none ![(33,33),(31,33),(39,41),(4,6)] := by decide

private theorem piece208 : checked node352 4 none ![(31,33),(31,33),(39,41),(4,6)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece207 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece209 : checked node334 4 none ![(31,32),(31,33),(42,43),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece210 : checked node351 4 none ![(33,33),(31,33),(42,43),(4,6)] := by decide

private theorem piece211 : checked node352 4 none ![(31,33),(31,33),(42,43),(4,6)] := splitPiece (transfer piece209 (by decide) (by decide)) (transfer piece210 (by decide) (by decide))

private theorem piece212 : checked node508 4 none ![(31,33),(31,33),(39,43),(4,6)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece211 (by decide) (by decide))

private theorem piece213 : checked node509 4 none ![(31,33),(31,33),(39,43),(0,6)] := splitPiece (transfer piece205 (by decide) (by decide)) (transfer piece212 (by decide) (by decide))

private theorem piece214 : checked node510 4 none ![(31,33),(27,33),(39,43),(0,6)] := splitPiece (transfer piece198 (by decide) (by decide)) (transfer piece213 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece215 : checked node275 4 none ![(31,33),(27,30),(44,47),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece216 : checked node448 4 none ![(31,33),(31,33),(44,45),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece217 : checked node450 4 none ![(31,33),(31,33),(44,45),(2,3)] := by decide

private theorem piece218 : checked node451 4 none ![(31,33),(31,33),(44,45),(0,3)] := splitPiece (transfer piece216 (by decide) (by decide)) (transfer piece217 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece219 : checked node448 4 none ![(31,33),(31,33),(46,47),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece220 : checked node450 4 none ![(31,33),(31,33),(46,47),(2,3)] := by decide

private theorem piece221 : checked node451 4 none ![(31,33),(31,33),(46,47),(0,3)] := splitPiece (transfer piece219 (by decide) (by decide)) (transfer piece220 (by decide) (by decide))

private theorem piece222 : checked node511 4 none ![(31,33),(31,33),(44,47),(0,3)] := splitPiece (transfer piece218 (by decide) (by decide)) (transfer piece221 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece223 : checked node454 4 none ![(31,33),(31,33),(44,45),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece224 : checked node454 4 none ![(31,33),(31,33),(46,47),(4,6)] := by decide

private theorem piece225 : checked node512 4 none ![(31,33),(31,33),(44,47),(4,6)] := splitPiece (transfer piece223 (by decide) (by decide)) (transfer piece224 (by decide) (by decide))

private theorem piece226 : checked node513 4 none ![(31,33),(31,33),(44,47),(0,6)] := splitPiece (transfer piece222 (by decide) (by decide)) (transfer piece225 (by decide) (by decide))

private theorem piece227 : checked node514 4 none ![(31,33),(27,33),(44,47),(0,6)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece226 (by decide) (by decide))

private theorem piece228 : checked node515 4 none ![(31,33),(27,33),(39,47),(0,6)] := splitPiece (transfer piece214 (by decide) (by decide)) (transfer piece227 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece229 : checked node360 4 none ![(31,33),(27,30),(39,43),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece230 : checked node383 4 none ![(31,33),(31,33),(39,41),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece231 : checked node404 4 none ![(31,32),(31,33),(39,41),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece232 : checked node425 4 none ![(33,33),(31,33),(39,41),(9,10)] := by decide

private theorem piece233 : checked node426 4 none ![(31,33),(31,33),(39,41),(9,10)] := splitPiece (transfer piece231 (by decide) (by decide)) (transfer piece232 (by decide) (by decide))

private theorem piece234 : checked node427 4 none ![(31,33),(31,33),(39,41),(7,10)] := splitPiece (transfer piece230 (by decide) (by decide)) (transfer piece233 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece235 : checked node383 4 none ![(31,33),(31,33),(42,43),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece236 : checked node404 4 none ![(31,32),(31,33),(42,43),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece237 : checked node425 4 none ![(33,33),(31,33),(42,43),(9,10)] := by decide

private theorem piece238 : checked node426 4 none ![(31,33),(31,33),(42,43),(9,10)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

private theorem piece239 : checked node427 4 none ![(31,33),(31,33),(42,43),(7,10)] := splitPiece (transfer piece235 (by decide) (by decide)) (transfer piece238 (by decide) (by decide))

private theorem piece240 : checked node516 4 none ![(31,33),(31,33),(39,43),(7,10)] := splitPiece (transfer piece234 (by decide) (by decide)) (transfer piece239 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece241 : checked node517 4 none ![(31,33),(31,33),(39,43),(11,13)] := by decide

private theorem piece242 : checked node518 4 none ![(31,33),(31,33),(39,43),(7,13)] := splitPiece (transfer piece240 (by decide) (by decide)) (transfer piece241 (by decide) (by decide))

private theorem piece243 : checked node519 4 none ![(31,33),(27,33),(39,43),(7,13)] := splitPiece (transfer piece229 (by decide) (by decide)) (transfer piece242 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece244 : checked node360 4 none ![(31,33),(27,30),(44,47),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece245 : checked node461 4 none ![(31,33),(31,33),(44,45),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece246 : checked node462 4 none ![(31,32),(31,33),(44,45),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece247 : checked node425 4 none ![(33,33),(31,33),(44,45),(9,10)] := by decide

private theorem piece248 : checked node463 4 none ![(31,33),(31,33),(44,45),(9,10)] := splitPiece (transfer piece246 (by decide) (by decide)) (transfer piece247 (by decide) (by decide))

private theorem piece249 : checked node464 4 none ![(31,33),(31,33),(44,45),(7,10)] := splitPiece (transfer piece245 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece250 : checked node461 4 none ![(31,33),(31,33),(46,47),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece251 : checked node462 4 none ![(31,32),(31,33),(46,47),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece252 : checked node425 4 none ![(33,33),(31,33),(46,47),(9,10)] := by decide

private theorem piece253 : checked node463 4 none ![(31,33),(31,33),(46,47),(9,10)] := splitPiece (transfer piece251 (by decide) (by decide)) (transfer piece252 (by decide) (by decide))

private theorem piece254 : checked node464 4 none ![(31,33),(31,33),(46,47),(7,10)] := splitPiece (transfer piece250 (by decide) (by decide)) (transfer piece253 (by decide) (by decide))

private theorem piece255 : checked node520 4 none ![(31,33),(31,33),(44,47),(7,10)] := splitPiece (transfer piece249 (by decide) (by decide)) (transfer piece254 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece256 : checked node521 4 none ![(31,33),(31,33),(44,47),(11,13)] := by decide

private theorem piece257 : checked node522 4 none ![(31,33),(31,33),(44,47),(7,13)] := splitPiece (transfer piece255 (by decide) (by decide)) (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node523 4 none ![(31,33),(27,33),(44,47),(7,13)] := splitPiece (transfer piece244 (by decide) (by decide)) (transfer piece257 (by decide) (by decide))

private theorem piece259 : checked node524 4 none ![(31,33),(27,33),(39,47),(7,13)] := splitPiece (transfer piece243 (by decide) (by decide)) (transfer piece258 (by decide) (by decide))

private theorem piece260 : checked node525 4 none ![(31,33),(27,33),(39,47),(0,13)] := splitPiece (transfer piece228 (by decide) (by decide)) (transfer piece259 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece261 : checked node275 4 none ![(31,33),(27,30),(48,52),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece262 : checked node448 4 none ![(31,33),(31,33),(48,50),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece263 : checked node450 4 none ![(31,33),(31,33),(48,50),(2,3)] := by decide

private theorem piece264 : checked node451 4 none ![(31,33),(31,33),(48,50),(0,3)] := splitPiece (transfer piece262 (by decide) (by decide)) (transfer piece263 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece265 : checked node448 4 none ![(31,33),(31,33),(51,52),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece266 : checked node450 4 none ![(31,33),(31,33),(51,52),(2,3)] := by decide

private theorem piece267 : checked node451 4 none ![(31,33),(31,33),(51,52),(0,3)] := splitPiece (transfer piece265 (by decide) (by decide)) (transfer piece266 (by decide) (by decide))

private theorem piece268 : checked node526 4 none ![(31,33),(31,33),(48,52),(0,3)] := splitPiece (transfer piece264 (by decide) (by decide)) (transfer piece267 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece269 : checked node454 4 none ![(31,33),(31,33),(48,50),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece270 : checked node454 4 none ![(31,33),(31,33),(51,52),(4,6)] := by decide

private theorem piece271 : checked node527 4 none ![(31,33),(31,33),(48,52),(4,6)] := splitPiece (transfer piece269 (by decide) (by decide)) (transfer piece270 (by decide) (by decide))

private theorem piece272 : checked node528 4 none ![(31,33),(31,33),(48,52),(0,6)] := splitPiece (transfer piece268 (by decide) (by decide)) (transfer piece271 (by decide) (by decide))

private theorem piece273 : checked node529 4 none ![(31,33),(27,33),(48,52),(0,6)] := splitPiece (transfer piece261 (by decide) (by decide)) (transfer piece272 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece274 : checked node275 4 none ![(31,33),(27,30),(53,56),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece275 : checked node448 4 none ![(31,33),(31,33),(53,54),(0,1)] := by decide

set_option maxHeartbeats 0 in
private theorem piece276 : checked node450 4 none ![(31,33),(31,33),(53,54),(2,3)] := by decide

private theorem piece277 : checked node451 4 none ![(31,33),(31,33),(53,54),(0,3)] := splitPiece (transfer piece275 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece278 : checked node481 4 none ![(31,33),(31,33),(55,56),(0,3)] := by decide

private theorem piece279 : checked node530 4 none ![(31,33),(31,33),(53,56),(0,3)] := splitPiece (transfer piece277 (by decide) (by decide)) (transfer piece278 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece280 : checked node454 4 none ![(31,33),(31,33),(53,54),(4,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece281 : checked node483 4 none ![(31,33),(31,33),(55,56),(4,6)] := by decide

private theorem piece282 : checked node531 4 none ![(31,33),(31,33),(53,56),(4,6)] := splitPiece (transfer piece280 (by decide) (by decide)) (transfer piece281 (by decide) (by decide))

private theorem piece283 : checked node532 4 none ![(31,33),(31,33),(53,56),(0,6)] := splitPiece (transfer piece279 (by decide) (by decide)) (transfer piece282 (by decide) (by decide))

private theorem piece284 : checked node533 4 none ![(31,33),(27,33),(53,56),(0,6)] := splitPiece (transfer piece274 (by decide) (by decide)) (transfer piece283 (by decide) (by decide))

private theorem piece285 : checked node534 4 none ![(31,33),(27,33),(48,56),(0,6)] := splitPiece (transfer piece273 (by decide) (by decide)) (transfer piece284 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece286 : checked node360 4 none ![(31,33),(27,30),(48,52),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece287 : checked node461 4 none ![(31,33),(31,33),(48,50),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece288 : checked node462 4 none ![(31,32),(31,33),(48,50),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece289 : checked node425 4 none ![(33,33),(31,33),(48,50),(9,10)] := by decide

private theorem piece290 : checked node463 4 none ![(31,33),(31,33),(48,50),(9,10)] := splitPiece (transfer piece288 (by decide) (by decide)) (transfer piece289 (by decide) (by decide))

private theorem piece291 : checked node464 4 none ![(31,33),(31,33),(48,50),(7,10)] := splitPiece (transfer piece287 (by decide) (by decide)) (transfer piece290 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece292 : checked node461 4 none ![(31,33),(31,33),(51,52),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece293 : checked node462 4 none ![(31,32),(31,33),(51,52),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece294 : checked node425 4 none ![(33,33),(31,33),(51,52),(9,10)] := by decide

private theorem piece295 : checked node463 4 none ![(31,33),(31,33),(51,52),(9,10)] := splitPiece (transfer piece293 (by decide) (by decide)) (transfer piece294 (by decide) (by decide))

private theorem piece296 : checked node464 4 none ![(31,33),(31,33),(51,52),(7,10)] := splitPiece (transfer piece292 (by decide) (by decide)) (transfer piece295 (by decide) (by decide))

private theorem piece297 : checked node535 4 none ![(31,33),(31,33),(48,52),(7,10)] := splitPiece (transfer piece291 (by decide) (by decide)) (transfer piece296 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece298 : checked node536 4 none ![(31,33),(31,33),(48,52),(11,13)] := by decide

private theorem piece299 : checked node537 4 none ![(31,33),(31,33),(48,52),(7,13)] := splitPiece (transfer piece297 (by decide) (by decide)) (transfer piece298 (by decide) (by decide))

private theorem piece300 : checked node538 4 none ![(31,33),(27,33),(48,52),(7,13)] := splitPiece (transfer piece286 (by decide) (by decide)) (transfer piece299 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece301 : checked node360 4 none ![(31,33),(27,30),(53,56),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece302 : checked node461 4 none ![(31,33),(31,33),(53,54),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece303 : checked node462 4 none ![(31,32),(31,33),(53,54),(9,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece304 : checked node425 4 none ![(33,33),(31,33),(53,54),(9,10)] := by decide

private theorem piece305 : checked node463 4 none ![(31,33),(31,33),(53,54),(9,10)] := splitPiece (transfer piece303 (by decide) (by decide)) (transfer piece304 (by decide) (by decide))

private theorem piece306 : checked node464 4 none ![(31,33),(31,33),(53,54),(7,10)] := splitPiece (transfer piece302 (by decide) (by decide)) (transfer piece305 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece307 : checked node491 4 none ![(31,33),(31,33),(55,56),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece308 : checked node493 4 none ![(31,33),(31,33),(55,56),(9,10)] := by decide

private theorem piece309 : checked node494 4 none ![(31,33),(31,33),(55,56),(7,10)] := splitPiece (transfer piece307 (by decide) (by decide)) (transfer piece308 (by decide) (by decide))

private theorem piece310 : checked node539 4 none ![(31,33),(31,33),(53,56),(7,10)] := splitPiece (transfer piece306 (by decide) (by decide)) (transfer piece309 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece311 : checked node540 4 none ![(31,33),(31,33),(53,56),(11,13)] := by decide

private theorem piece312 : checked node541 4 none ![(31,33),(31,33),(53,56),(7,13)] := splitPiece (transfer piece310 (by decide) (by decide)) (transfer piece311 (by decide) (by decide))

private theorem piece313 : checked node542 4 none ![(31,33),(27,33),(53,56),(7,13)] := splitPiece (transfer piece301 (by decide) (by decide)) (transfer piece312 (by decide) (by decide))

private theorem piece314 : checked node543 4 none ![(31,33),(27,33),(48,56),(7,13)] := splitPiece (transfer piece300 (by decide) (by decide)) (transfer piece313 (by decide) (by decide))

private theorem piece315 : checked node544 4 none ![(31,33),(27,33),(48,56),(0,13)] := splitPiece (transfer piece285 (by decide) (by decide)) (transfer piece314 (by decide) (by decide))

private theorem piece316 : checked node545 4 none ![(31,33),(27,33),(39,56),(0,13)] := splitPiece (transfer piece260 (by decide) (by decide)) (transfer piece315 (by decide) (by decide))

private theorem piece317 : checked node546 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(48,56),(0,6)] := midPiece (transfer piece316 (by decide) (by decide))

private theorem piece318 : checked node547 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(0,6)] := splitPiece (transfer piece197 (by decide) (by decide)) (transfer piece317 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece319 : checked node255 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(48,56),(7,12)] := by decide

private theorem piece320 : checked node546 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(48,56),(7,12)] := midPiece (transfer piece316 (by decide) (by decide))

private theorem piece321 : checked node548 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(7,12)] := splitPiece (transfer piece319 (by decide) (by decide)) (transfer piece320 (by decide) (by decide))

private theorem piece322 : checked node549 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(0,12)] := splitPiece (transfer piece318 (by decide) (by decide)) (transfer piece321 (by decide) (by decide))

private theorem piece323 : checked node550 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,56),(0,12)] := splitPiece (transfer piece196 (by decide) (by decide)) (transfer piece322 (by decide) (by decide))

private theorem piece324 : checked node551 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,35),(30,30),(39,56),(0,12)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece323 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece325 : checked node553 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,26),(30,30),(39,56),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece326 : checked node560 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(39,47),(13,19)] := by decide

private theorem piece327 : checked node503 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(39,47),(13,19)] := midPiece (transfer piece190 (by decide) (by decide))

private theorem piece328 : checked node561 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(13,19)] := splitPiece (transfer piece326 (by decide) (by decide)) (transfer piece327 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece329 : checked node553 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(39,47),(20,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece330 : checked node2 4 none ![(31,33),(27,33),(29,35),(7,13)] := by decide

private theorem piece331 : checked node562 4 none ![(31,33),(27,33),(29,42),(7,13)] := splitPiece (transfer piece330 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece332 : checked node563 4 none ![(31,33),(27,33),(43,56),(7,13)] := splitPiece (transfer piece148 (by decide) (by decide)) (transfer piece187 (by decide) (by decide))

private theorem piece333 : checked node564 4 none ![(31,33),(27,33),(29,56),(7,13)] := splitPiece (transfer piece331 (by decide) (by decide)) (transfer piece332 (by decide) (by decide))

private theorem piece334 : checked node565 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(39,47),(20,25)] := midPiece (transfer piece333 (by decide) (by decide))

private theorem piece335 : checked node566 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(20,25)] := splitPiece (transfer piece329 (by decide) (by decide)) (transfer piece334 (by decide) (by decide))

private theorem piece336 : checked node567 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,47),(13,25)] := splitPiece (transfer piece328 (by decide) (by decide)) (transfer piece335 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece337 : checked node560 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(48,56),(13,19)] := by decide

private theorem piece338 : checked node546 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(48,56),(13,19)] := midPiece (transfer piece316 (by decide) (by decide))

private theorem piece339 : checked node568 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(13,19)] := splitPiece (transfer piece337 (by decide) (by decide)) (transfer piece338 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece340 : checked node553 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,31),(30,30),(48,56),(20,25)] := by decide

private theorem piece341 : checked node569 4 none ![(31,33),(27,33),(39,56),(7,13)] := splitPiece (transfer piece259 (by decide) (by decide)) (transfer piece314 (by decide) (by decide))

private theorem piece342 : checked node570 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(32,35),(30,30),(48,56),(20,25)] := midPiece (transfer piece341 (by decide) (by decide))

private theorem piece343 : checked node571 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(20,25)] := splitPiece (transfer piece340 (by decide) (by decide)) (transfer piece342 (by decide) (by decide))

private theorem piece344 : checked node572 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(48,56),(13,25)] := splitPiece (transfer piece339 (by decide) (by decide)) (transfer piece343 (by decide) (by decide))

private theorem piece345 : checked node573 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(27,35),(30,30),(39,56),(13,25)] := splitPiece (transfer piece336 (by decide) (by decide)) (transfer piece344 (by decide) (by decide))

private theorem piece346 : checked node574 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,35),(30,30),(39,56),(13,25)] := splitPiece (transfer piece325 (by decide) (by decide)) (transfer piece345 (by decide) (by decide))

private theorem piece347 : checked node575 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,35),(30,30),(39,56),(0,25)] := splitPiece (transfer piece324 (by decide) (by decide)) (transfer piece346 (by decide) (by decide))

private theorem piece348 : checked node576 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(18,35),(30,30),(21,56),(0,25)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece347 (by decide) (by decide))

private theorem piece349 : checked node577 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(0,35),(30,30),(21,56),(0,25)] := splitPiece (transfer piece58 (by decide) (by decide)) (transfer piece348 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece350 : checked node14 4 (some (1,![(0,33),(17,55),(29,56),(0,13)])) ![(0,35),(13,55),(30,30),(0,25)] := by decide

private theorem piece351 : checked node578 5 none ![(0,31),(21,55),(39,56),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece43 (by decide) (by decide)
  · exact transfer piece349 (by decide) (by decide)
  · exact transfer piece350 (by decide) (by decide)
  · trivial

private theorem piece352 : checked node579 5 (some (0,![(0,31),(23,55),(45,56),(0,45)])) ![(0,31),(21,55),(39,56),(0,0)] := endPiece (transfer piece351 (by decide) (by decide))

private theorem piece353 : checked node580 6 none ![(0,27),(29,55),(56,56),(0,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece42 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece352 (by decide) (by decide)

private theorem piece354 : checked node581 6 none ![(0,27),(1,55),(56,56),(0,28)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece353 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece355 : checked node586 6 none ![(28,55),(1,28),(56,56),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece356 : checked node601 6 none ![(28,34),(29,35),(56,56),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece357 : checked node612 6 none ![(28,34),(29,35),(56,56),(4,7)] := by decide

private theorem piece358 : checked node613 6 none ![(28,34),(29,35),(56,56),(0,7)] := splitPiece (transfer piece356 (by decide) (by decide)) (transfer piece357 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece359 : checked node614 6 none ![(28,34),(36,42),(56,56),(0,7)] := by decide

private theorem piece360 : checked node615 6 none ![(28,34),(29,42),(56,56),(0,7)] := splitPiece (transfer piece358 (by decide) (by decide)) (transfer piece359 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece361 : checked node618 6 none ![(35,41),(29,42),(56,56),(0,7)] := by decide

private theorem piece362 : checked node619 6 none ![(28,41),(29,42),(56,56),(0,7)] := splitPiece (transfer piece360 (by decide) (by decide)) (transfer piece361 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece363 : checked node625 6 none ![(28,41),(29,42),(56,56),(8,14)] := by decide

private theorem piece364 : checked node626 6 none ![(28,41),(29,42),(56,56),(0,14)] := splitPiece (transfer piece362 (by decide) (by decide)) (transfer piece363 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece365 : checked node645 6 none ![(28,41),(43,55),(56,56),(0,14)] := by decide

private theorem piece366 : checked node646 6 none ![(28,41),(29,55),(56,56),(0,14)] := splitPiece (transfer piece364 (by decide) (by decide)) (transfer piece365 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece367 : checked node649 6 none ![(42,55),(29,55),(56,56),(0,14)] := by decide

private theorem piece368 : checked node650 6 none ![(28,55),(29,55),(56,56),(0,14)] := splitPiece (transfer piece366 (by decide) (by decide)) (transfer piece367 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece369 : checked node655 6 none ![(28,34),(29,42),(56,56),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece370 : checked node624 6 none ![(35,41),(29,42),(56,56),(15,28)] := by decide

private theorem piece371 : checked node656 6 none ![(28,41),(29,42),(56,56),(15,28)] := splitPiece (transfer piece369 (by decide) (by decide)) (transfer piece370 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece372 : checked node666 6 none ![(28,41),(43,55),(56,56),(15,28)] := by decide

private theorem piece373 : checked node667 6 none ![(28,41),(29,55),(56,56),(15,28)] := splitPiece (transfer piece371 (by decide) (by decide)) (transfer piece372 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece374 : checked node649 6 none ![(42,55),(29,55),(56,56),(15,28)] := by decide

private theorem piece375 : checked node668 6 none ![(28,55),(29,55),(56,56),(15,28)] := splitPiece (transfer piece373 (by decide) (by decide)) (transfer piece374 (by decide) (by decide))

private theorem piece376 : checked node669 6 none ![(28,55),(29,55),(56,56),(0,28)] := splitPiece (transfer piece368 (by decide) (by decide)) (transfer piece375 (by decide) (by decide))

private theorem piece377 : checked node670 6 none ![(28,55),(1,55),(56,56),(0,28)] := splitPiece (transfer piece355 (by decide) (by decide)) (transfer piece376 (by decide) (by decide))

private theorem piece378 : checked node671 6 none ![(0,55),(1,55),(56,56),(0,28)] := splitPiece (transfer piece354 (by decide) (by decide)) (transfer piece377 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece379 : checked node38 6 none ![(0,27),(1,28),(56,56),(29,56)] := by decide

private theorem piece380 : checked node177 5 none ![(0,0),(21,55),(39,56),(3,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece40 (by decide) (by decide)

private theorem piece381 : checked node178 5 (some (0,![(0,31),(23,55),(45,56),(11,56)])) ![(0,0),(21,55),(39,56),(3,56)] := endPiece (transfer piece380 (by decide) (by decide))

private theorem piece382 : checked node672 6 none ![(0,27),(29,55),(56,56),(29,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece381 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

private theorem piece383 : checked node673 6 none ![(0,27),(1,55),(56,56),(29,56)] := splitPiece (transfer piece379 (by decide) (by decide)) (transfer piece382 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece384 : checked node0 6 none ![(28,55),(1,55),(56,56),(29,56)] := by decide

private theorem piece385 : checked node674 6 none ![(0,55),(1,55),(56,56),(29,56)] := splitPiece (transfer piece383 (by decide) (by decide)) (transfer piece384 (by decide) (by decide))

private theorem piece386 : checked node675 6 none ![(0,55),(1,55),(56,56),(0,56)] := splitPiece (transfer piece378 (by decide) (by decide)) (transfer piece385 (by decide) (by decide))

private theorem piece387 : checked node676 6 (some (0,![(0,55),(1,55),(1,56),(0,56)])) ![(0,55),(1,55),(56,56),(0,56)] := endPiece (transfer piece386 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece388 : checked node17 5 (some (0,![(0,55),(1,55),(1,56),(39,56)])) ![(12,12),(1,55),(1,56),(31,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece389 : checked node680 5 (some (0,![(0,55),(1,55),(1,56),(39,56)])) ![(0,55),(12,12),(1,56),(31,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece390 : checked node682 4 (some (0,![(0,55),(1,55),(1,23),(13,56)])) ![(30,30),(1,55),(1,29),(5,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece391 : checked node683 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(22,22),(23,37),(1,47),(0,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece392 : checked node3 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,45),(5,22),(0,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece393 : checked node67 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,30),(23,39),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece394 : checked node3 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,30),(23,31),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece395 : checked node706 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,22),(32,39),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece396 : checked node723 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(23,30),(32,39),(15,28)] := by decide

private theorem piece397 : checked node724 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,30),(32,39),(15,28)] := splitPiece (transfer piece395 (by decide) (by decide)) (transfer piece396 (by decide) (by decide))

private theorem piece398 : checked node725 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,30),(23,39),(15,28)] := splitPiece (transfer piece394 (by decide) (by decide)) (transfer piece397 (by decide) (by decide))

private theorem piece399 : checked node726 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,30),(23,39),(0,28)] := splitPiece (transfer piece393 (by decide) (by decide)) (transfer piece398 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece400 : checked node67 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,45),(23,39),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece401 : checked node3 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,45),(23,31),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece402 : checked node743 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,38),(32,39),(15,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece403 : checked node753 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(39,45),(32,39),(15,28)] := by decide

private theorem piece404 : checked node754 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,45),(32,39),(15,28)] := splitPiece (transfer piece402 (by decide) (by decide)) (transfer piece403 (by decide) (by decide))

private theorem piece405 : checked node755 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,45),(23,39),(15,28)] := splitPiece (transfer piece401 (by decide) (by decide)) (transfer piece404 (by decide) (by decide))

private theorem piece406 : checked node756 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(31,45),(23,39),(0,28)] := splitPiece (transfer piece400 (by decide) (by decide)) (transfer piece405 (by decide) (by decide))

private theorem piece407 : checked node757 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,45),(23,39),(0,28)] := splitPiece (transfer piece399 (by decide) (by decide)) (transfer piece406 (by decide) (by decide))

private theorem piece408 : checked node758 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,45),(5,39),(0,28)] := splitPiece (transfer piece392 (by decide) (by decide)) (transfer piece407 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece409 : checked node17 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,45),(5,39),(29,56)] := by decide

private theorem piece410 : checked node759 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(4,4),(15,45),(5,39),(0,56)] := splitPiece (transfer piece408 (by decide) (by decide)) (transfer piece409 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece411 : checked node65 2 (some (1,![(0,55),(19,41),(13,31),(0,56)])) ![(0,55),(15,45),(5,39),(4,4)] := by decide

private theorem piece412 : checked node760 3 none ![(0,55),(23,37),(22,22),(0,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece410 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece411 (by decide) (by decide)

private theorem piece413 : checked node761 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,55),(23,37),(22,22),(0,56)] := endPiece (transfer piece412 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece414 : checked node762 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,27),(23,37),(1,24),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece415 : checked node3 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,13),(23,37),(25,36),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece416 : checked node2 3 none ![(0,17),(27,33),(25,35),(5,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece417 : checked node768 3 none ![(0,8),(27,33),(25,30),(23,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece418 : checked node2 3 none ![(0,4),(27,33),(31,35),(23,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece419 : checked node771 3 none ![(0,2),(27,30),(31,35),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece420 : checked node782 3 none ![(3,4),(27,28),(31,33),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece421 : checked node789 3 none ![(3,4),(29,30),(31,33),(28,31)] := by decide

private theorem piece422 : checked node790 3 none ![(3,4),(27,30),(31,33),(28,31)] := splitPiece (transfer piece420 (by decide) (by decide)) (transfer piece421 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece423 : checked node112 3 none ![(3,4),(27,30),(34,35),(28,31)] := by decide

private theorem piece424 : checked node791 3 none ![(3,4),(27,30),(31,35),(28,31)] := splitPiece (transfer piece422 (by decide) (by decide)) (transfer piece423 (by decide) (by decide))

private theorem piece425 : checked node792 3 none ![(0,4),(27,30),(31,35),(28,31)] := splitPiece (transfer piece419 (by decide) (by decide)) (transfer piece424 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece426 : checked node794 3 none ![(0,2),(31,33),(31,35),(28,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece427 : checked node13 3 none ![(3,4),(31,33),(31,33),(28,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece428 : checked node800 3 none ![(3,4),(31,32),(31,33),(30,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece429 : checked node806 3 none ![(3,4),(33,33),(31,33),(30,31)] := by decide

private theorem piece430 : checked node807 3 none ![(3,4),(31,33),(31,33),(30,31)] := splitPiece (transfer piece428 (by decide) (by decide)) (transfer piece429 (by decide) (by decide))

private theorem piece431 : checked node808 3 none ![(3,4),(31,33),(31,33),(28,31)] := splitPiece (transfer piece427 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece432 : checked node112 3 none ![(3,4),(31,33),(34,35),(28,31)] := by decide

private theorem piece433 : checked node809 3 none ![(3,4),(31,33),(31,35),(28,31)] := splitPiece (transfer piece431 (by decide) (by decide)) (transfer piece432 (by decide) (by decide))

private theorem piece434 : checked node810 3 none ![(0,4),(31,33),(31,35),(28,31)] := splitPiece (transfer piece426 (by decide) (by decide)) (transfer piece433 (by decide) (by decide))

private theorem piece435 : checked node811 3 none ![(0,4),(27,33),(31,35),(28,31)] := splitPiece (transfer piece425 (by decide) (by decide)) (transfer piece434 (by decide) (by decide))

private theorem piece436 : checked node812 3 none ![(0,4),(27,33),(31,35),(23,31)] := splitPiece (transfer piece418 (by decide) (by decide)) (transfer piece435 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece437 : checked node305 3 none ![(5,8),(27,33),(31,35),(23,31)] := by decide

private theorem piece438 : checked node813 3 none ![(0,8),(27,33),(31,35),(23,31)] := splitPiece (transfer piece436 (by decide) (by decide)) (transfer piece437 (by decide) (by decide))

private theorem piece439 : checked node814 3 none ![(0,8),(27,33),(25,35),(23,31)] := splitPiece (transfer piece417 (by decide) (by decide)) (transfer piece438 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece440 : checked node822 3 none ![(0,8),(27,33),(25,30),(32,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece441 : checked node86 3 none ![(0,2),(27,30),(31,35),(32,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece442 : checked node823 3 none ![(3,4),(27,28),(31,33),(32,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece443 : checked node824 3 none ![(3,4),(29,30),(31,33),(32,35)] := by decide

private theorem piece444 : checked node825 3 none ![(3,4),(27,30),(31,33),(32,35)] := splitPiece (transfer piece442 (by decide) (by decide)) (transfer piece443 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece445 : checked node112 3 none ![(3,4),(27,30),(34,35),(32,35)] := by decide

private theorem piece446 : checked node826 3 none ![(3,4),(27,30),(31,35),(32,35)] := splitPiece (transfer piece444 (by decide) (by decide)) (transfer piece445 (by decide) (by decide))

private theorem piece447 : checked node827 3 none ![(0,4),(27,30),(31,35),(32,35)] := splitPiece (transfer piece441 (by decide) (by decide)) (transfer piece446 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece448 : checked node86 3 none ![(0,2),(31,33),(31,35),(32,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece449 : checked node124 3 none ![(3,4),(31,32),(31,33),(32,33)] := by decide

set_option maxHeartbeats 0 in
private theorem piece450 : checked node130 3 none ![(3,4),(33,33),(31,33),(32,33)] := by decide

private theorem piece451 : checked node131 3 none ![(3,4),(31,33),(31,33),(32,33)] := splitPiece (transfer piece449 (by decide) (by decide)) (transfer piece450 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece452 : checked node39 3 none ![(3,4),(31,33),(31,33),(34,35)] := by decide

private theorem piece453 : checked node132 3 none ![(3,4),(31,33),(31,33),(32,35)] := splitPiece (transfer piece451 (by decide) (by decide)) (transfer piece452 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece454 : checked node112 3 none ![(3,4),(31,33),(34,35),(32,35)] := by decide

private theorem piece455 : checked node133 3 none ![(3,4),(31,33),(31,35),(32,35)] := splitPiece (transfer piece453 (by decide) (by decide)) (transfer piece454 (by decide) (by decide))

private theorem piece456 : checked node828 3 none ![(0,4),(31,33),(31,35),(32,35)] := splitPiece (transfer piece448 (by decide) (by decide)) (transfer piece455 (by decide) (by decide))

private theorem piece457 : checked node829 3 none ![(0,4),(27,33),(31,35),(32,35)] := splitPiece (transfer piece447 (by decide) (by decide)) (transfer piece456 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece458 : checked node39 3 none ![(0,4),(27,33),(31,35),(36,39)] := by decide

private theorem piece459 : checked node830 3 none ![(0,4),(27,33),(31,35),(32,39)] := splitPiece (transfer piece457 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece460 : checked node0 3 none ![(5,8),(27,33),(31,35),(32,39)] := by decide

private theorem piece461 : checked node831 3 none ![(0,8),(27,33),(31,35),(32,39)] := splitPiece (transfer piece459 (by decide) (by decide)) (transfer piece460 (by decide) (by decide))

private theorem piece462 : checked node832 3 none ![(0,8),(27,33),(25,35),(32,39)] := splitPiece (transfer piece440 (by decide) (by decide)) (transfer piece461 (by decide) (by decide))

private theorem piece463 : checked node833 3 none ![(0,8),(27,33),(25,35),(23,39)] := splitPiece (transfer piece439 (by decide) (by decide)) (transfer piece462 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece464 : checked node836 3 none ![(9,17),(27,33),(25,35),(23,39)] := by decide

private theorem piece465 : checked node837 3 none ![(0,17),(27,33),(25,35),(23,39)] := splitPiece (transfer piece463 (by decide) (by decide)) (transfer piece464 (by decide) (by decide))

private theorem piece466 : checked node838 3 none ![(0,17),(27,33),(25,35),(5,39)] := splitPiece (transfer piece416 (by decide) (by decide)) (transfer piece465 (by decide) (by decide))

private theorem piece467 : checked node839 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,13),(23,37),(37,47),(22,22)] := midPiece (transfer piece466 (by decide) (by decide))

private theorem piece468 : checked node840 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,13),(23,37),(25,47),(22,22)] := splitPiece (transfer piece415 (by decide) (by decide)) (transfer piece467 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece469 : checked node856 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(14,27),(23,37),(25,47),(22,22)] := by decide

private theorem piece470 : checked node857 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,27),(23,37),(25,47),(22,22)] := splitPiece (transfer piece468 (by decide) (by decide)) (transfer piece469 (by decide) (by decide))

private theorem piece471 : checked node858 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,27),(23,37),(1,47),(22,22)] := splitPiece (transfer piece414 (by decide) (by decide)) (transfer piece470 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece472 : checked node874 3 none ![(25,55),(27,33),(1,18),(5,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece473 : checked node888 3 none ![(25,55),(27,33),(19,35),(5,39)] := by decide

private theorem piece474 : checked node889 3 none ![(25,55),(27,33),(1,35),(5,39)] := splitPiece (transfer piece472 (by decide) (by decide)) (transfer piece473 (by decide) (by decide))

private theorem piece475 : checked node890 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(28,55),(23,37),(1,47),(22,22)] := midPiece (transfer piece474 (by decide) (by decide))

private theorem piece476 : checked node891 3 (some (2,![(0,55),(27,33),(1,35),(0,56)])) ![(0,55),(23,37),(1,47),(22,22)] := splitPiece (transfer piece471 (by decide) (by decide)) (transfer piece475 (by decide) (by decide))

private theorem piece477 : checked node892 4 none ![(0,55),(30,30),(1,29),(5,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece391 (by decide) (by decide)
  · trivial
  · exact transfer piece413 (by decide) (by decide)
  · exact transfer piece476 (by decide) (by decide)

private theorem piece478 : checked node893 4 (some (0,![(0,55),(1,55),(1,23),(13,56)])) ![(0,55),(30,30),(1,29),(5,56)] := endPiece (transfer piece477 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece479 : checked node14 4 (some (0,![(0,55),(1,55),(1,23),(13,56)])) ![(0,55),(1,55),(1,29),(30,30)] := by decide

private theorem piece480 : checked node894 5 none ![(0,55),(1,55),(12,12),(31,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece390 (by decide) (by decide)
  · exact transfer piece478 (by decide) (by decide)
  · trivial
  · exact transfer piece479 (by decide) (by decide)

private theorem piece481 : checked node895 5 (some (0,![(0,55),(1,55),(1,56),(39,56)])) ![(0,55),(1,55),(12,12),(31,56)] := endPiece (transfer piece480 (by decide) (by decide))

private theorem piece482 : checked node896 6 none ![(0,55),(1,55),(1,56),(56,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece388 (by decide) (by decide)
  · exact transfer piece389 (by decide) (by decide)
  · exact transfer piece481 (by decide) (by decide)
  · trivial

private theorem piece483 : checked node897 6 (some (0,![(0,55),(1,55),(1,56),(0,56)])) ![(0,55),(1,55),(1,56),(56,56)] := endPiece (transfer piece482 (by decide) (by decide))

private theorem piece484 : checked node898 7 none ![(0,55),(1,55),(1,56),(0,56)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece387 (by decide) (by decide)
  · exact transfer piece483 (by decide) (by decide)

private theorem dead : checked node898 7 none (cap) := transfer piece484 rfl (by decide)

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
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![12,24,54,78] : Fin 4 → ℝ) i) : 2*L ≤ 168*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<28) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node898 7 dead T (h.shift n0)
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

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 0 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(7/1:ℝ)*a ∨ U<(7/2:ℝ)*b ∨ U<(14/9:ℝ)*c ∨ U<(14/13:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/168) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric28

end Patrolling
