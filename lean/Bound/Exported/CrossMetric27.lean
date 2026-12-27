import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric27

private def cap : CenteredBox 4 := ![(0,53),(1,53),(1,54),(0,54)]

def pos (i : Fin 1) (j : Fin 28) : ℕ :=
  (#[#[0,6,12,18,24,30,36,42,48,54,60,66,72,78,84,90,96,102,108,114,120,126,132,138,144,150,156,162]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,24,48,78]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54],
    #[25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,16,32,52]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54],
    #[17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6,12,24,39]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,8,16,26]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 55) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,54,54,54,54,54,54,54,54,54,54]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 3 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1]]

private def lo : Fin 3 → Fin 3 → Fin 4 → MetricCell 27 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1]]

private def hi : Fin 3 → Fin 3 → Fin 4 → MetricCell 27 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1]]

private def angle (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 3 → ℝ := ![2/3,1/2,1/3]

private def node0 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .midState node0

private def node2 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .ask 18 ![.empty, .empty, node3, .empty]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node5]

private def node7 : MidTree 4 := .endState node6

private def node8 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, .empty]

private def node9 : MidTree 4 := .midState node2

private def node10 : MidTree 4 := .ask 15 ![.empty, .empty, node9, .empty]

private def node11 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, .empty]

private def node12 : MidTree 4 := .split 3 26 node2 node0

private def node13 : MidTree 4 := .split 1 4 node12 node12

private def node14 : MidTree 4 := .split 0 19 node13 node13

private def node15 : MidTree 4 := .split 1 11 node12 node12

private def node16 : MidTree 4 := .split 0 19 node15 node15

private def node17 : MidTree 4 := .split 1 7 node14 node16

private def node18 : MidTree 4 := .split 3 22 node11 node17

private def node19 : MidTree 4 := .split 0 27 node13 node13

private def node20 : MidTree 4 := .split 0 27 node15 node15

private def node21 : MidTree 4 := .split 1 7 node19 node20

private def node22 : MidTree 4 := .split 3 22 node11 node21

private def node23 : MidTree 4 := .split 0 23 node18 node22

private def node24 : MidTree 4 := .split 1 18 node12 node12

private def node25 : MidTree 4 := .split 0 19 node24 node24

private def node26 : MidTree 4 := .split 0 19 node12 node12

private def node27 : MidTree 4 := .split 1 21 node25 node26

private def node28 : MidTree 4 := .split 3 22 node11 node27

private def node29 : MidTree 4 := .split 0 27 node24 node24

private def node30 : MidTree 4 := .split 0 27 node12 node12

private def node31 : MidTree 4 := .split 1 21 node29 node30

private def node32 : MidTree 4 := .split 3 22 node11 node31

private def node33 : MidTree 4 := .split 0 23 node28 node32

private def node34 : MidTree 4 := .split 1 14 node23 node33

private def node35 : MidTree 4 := .split 3 14 node11 node34

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .ask 16 ![.empty, .empty, node36, .empty]

private def node38 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node39 : MidTree 4 := .split 3 26 node38 node0

private def node40 : MidTree 4 := .split 0 28 node39 node39

private def node41 : MidTree 4 := .split 1 5 node40 node40

private def node42 : MidTree 4 := .split 1 5 node39 node39

private def node43 : MidTree 4 := .split 0 31 node41 node42

private def node44 : MidTree 4 := .split 3 22 node38 node43

private def node45 : MidTree 4 := .split 1 15 node40 node40

private def node46 : MidTree 4 := .split 1 15 node39 node39

private def node47 : MidTree 4 := .split 0 31 node45 node46

private def node48 : MidTree 4 := .split 3 22 node38 node47

private def node49 : MidTree 4 := .split 1 10 node44 node48

private def node50 : MidTree 4 := .split 3 14 node38 node49

private def node51 : MidTree 4 := .endState node50

private def node52 : MidTree 4 := .ask 19 ![.empty, .empty, node51, .empty]

private def node53 : MidTree 4 := .split 1 5 node12 node12

private def node54 : MidTree 4 := .split 0 36 node53 node53

private def node55 : MidTree 4 := .split 3 22 node11 node54

private def node56 : MidTree 4 := .split 1 15 node12 node12

private def node57 : MidTree 4 := .split 0 36 node56 node56

private def node58 : MidTree 4 := .split 3 22 node11 node57

private def node59 : MidTree 4 := .split 1 10 node55 node58

private def node60 : MidTree 4 := .split 3 14 node8 node59

private def node61 : MidTree 4 := .endState node60

private def node62 : MidTree 4 := .ask 15 ![.empty, .empty, node61, .empty]

private def node63 : MidTree 4 := .split 0 33 node52 node62

private def node64 : MidTree 4 := .split 2 36 node2 node63

private def node65 : MidTree 4 := .split 1 10 node40 node40

private def node66 : MidTree 4 := .split 1 10 node39 node39

private def node67 : MidTree 4 := .split 0 31 node65 node66

private def node68 : MidTree 4 := .split 3 22 node38 node67

private def node69 : MidTree 4 := .split 1 22 node40 node40

private def node70 : MidTree 4 := .split 1 22 node39 node39

private def node71 : MidTree 4 := .split 0 31 node69 node70

private def node72 : MidTree 4 := .split 3 22 node38 node71

private def node73 : MidTree 4 := .split 1 16 node68 node72

private def node74 : MidTree 4 := .split 3 14 node38 node73

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 19 ![.empty, .empty, node75, .empty]

private def node77 : MidTree 4 := .split 0 36 node12 node12

private def node78 : MidTree 4 := .split 1 10 node77 node77

private def node79 : MidTree 4 := .split 3 22 node11 node78

private def node80 : MidTree 4 := .split 1 22 node12 node12

private def node81 : MidTree 4 := .split 0 36 node80 node80

private def node82 : MidTree 4 := .split 3 22 node11 node81

private def node83 : MidTree 4 := .split 1 16 node79 node82

private def node84 : MidTree 4 := .split 3 14 node8 node83

private def node85 : MidTree 4 := .endState node84

private def node86 : MidTree 4 := .ask 15 ![.empty, .empty, node85, .empty]

private def node87 : MidTree 4 := .split 0 33 node76 node86

private def node88 : MidTree 4 := .split 2 36 node2 node87

private def node89 : MidTree 4 := .split 1 12 node64 node88

private def node90 : MidTree 4 := .split 0 28 node37 node89

private def node91 : MidTree 4 := .endState node0

private def node92 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, node91]

private def node93 : MidTree 4 := .split 0 33 node52 node92

private def node94 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node95 : MidTree 4 := .split 0 33 node52 node94

private def node96 : MidTree 4 := .split 2 48 node93 node95

private def node97 : MidTree 4 := .split 0 33 node76 node94

private def node98 : MidTree 4 := .split 2 48 node87 node97

private def node99 : MidTree 4 := .split 1 12 node96 node98

private def node100 : MidTree 4 := .split 0 28 node37 node99

private def node101 : MidTree 4 := .split 2 42 node90 node100

private def node102 : MidTree 4 := .split 0 18 node10 node101

private def node103 : MidTree 4 := .split 2 30 node8 node102

private def node104 : MidTree 4 := .endState node103

private def node105 : MidTree 4 := .ask 2 ![node7, .empty, .empty, node104]

private def node106 : MidTree 4 := .endState node105

private def node107 : MidTree 4 := .askAt 2 6 ![node1, node106, .empty, .empty]

private def node108 : MidTree 4 := .endState node107

private def node109 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node108]

private def node110 : MidTree 4 := .split 3 27 node38 node0

private def node111 : MidTree 4 := .endState node110

private def node112 : MidTree 4 := .endState node38

private def node113 : MidTree 4 := .ask 2 ![node111, .empty, .empty, node112]

private def node114 : MidTree 4 := .endState node113

private def node115 : MidTree 4 := .endState node8

private def node116 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node117 : MidTree 4 := .endState node116

private def node118 : MidTree 4 := .split 3 25 node2 node0

private def node119 : MidTree 4 := .split 1 30 node118 node118

private def node120 : MidTree 4 := .split 3 25 node38 node0

private def node121 : MidTree 4 := .split 1 30 node120 node120

private def node122 : MidTree 4 := .split 2 29 node119 node121

private def node123 : MidTree 4 := .split 3 31 node122 node0

private def node124 : MidTree 4 := .midState node123

private def node125 : MidTree 4 := .midState node38

private def node126 : MidTree 4 := .askAt 2 4 ![node124, .empty, .empty, node125]

private def node127 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node128 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node129 : MidTree 4 := .split 0 4 node128 node0

private def node130 : MidTree 4 := .split 3 42 node129 node129

private def node131 : MidTree 4 := .split 1 24 node130 node130

private def node132 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node133 : MidTree 4 := .split 2 27 node131 node132

private def node134 : MidTree 4 := .split 0 2 node127 node133

private def node135 : MidTree 4 := .split 1 24 node129 node129

private def node136 : MidTree 4 := .split 2 27 node135 node132

private def node137 : MidTree 4 := .split 0 2 node127 node136

private def node138 : MidTree 4 := .split 3 44 node134 node137

private def node139 : MidTree 4 := .split 1 28 node130 node130

private def node140 : MidTree 4 := .split 2 27 node139 node132

private def node141 : MidTree 4 := .split 0 2 node127 node140

private def node142 : MidTree 4 := .split 1 28 node129 node129

private def node143 : MidTree 4 := .split 2 27 node142 node132

private def node144 : MidTree 4 := .split 0 2 node127 node143

private def node145 : MidTree 4 := .split 3 44 node141 node144

private def node146 : MidTree 4 := .split 1 26 node138 node145

private def node147 : MidTree 4 := .split 2 30 node146 node132

private def node148 : MidTree 4 := .split 0 5 node147 node0

private def node149 : MidTree 4 := .split 1 32 node130 node130

private def node150 : MidTree 4 := .split 2 27 node149 node132

private def node151 : MidTree 4 := .split 0 2 node127 node150

private def node152 : MidTree 4 := .split 1 32 node129 node129

private def node153 : MidTree 4 := .split 2 27 node152 node132

private def node154 : MidTree 4 := .split 0 2 node127 node153

private def node155 : MidTree 4 := .split 3 44 node151 node154

private def node156 : MidTree 4 := .split 2 27 node130 node132

private def node157 : MidTree 4 := .split 0 2 node127 node156

private def node158 : MidTree 4 := .split 2 27 node129 node132

private def node159 : MidTree 4 := .split 0 2 node127 node158

private def node160 : MidTree 4 := .split 3 44 node157 node159

private def node161 : MidTree 4 := .split 1 34 node155 node160

private def node162 : MidTree 4 := .split 2 30 node161 node132

private def node163 : MidTree 4 := .split 0 5 node162 node0

private def node164 : MidTree 4 := .split 1 30 node148 node163

private def node165 : MidTree 4 := .split 0 5 node132 node0

private def node166 : MidTree 4 := .split 1 30 node165 node165

private def node167 : MidTree 4 := .split 2 35 node164 node166

private def node168 : MidTree 4 := .midState node167

private def node169 : MidTree 4 := .askAt 1 27 ![.empty, .empty, .empty, node168]

private def node170 : MidTree 4 := .split 2 32 node126 node169

private def node171 : MidTree 4 := .split 3 27 node38 node170

private def node172 : MidTree 4 := .split 3 20 node38 node171

private def node173 : MidTree 4 := .midState node172

private def node174 : MidTree 4 := .split 2 34 node117 node173

private def node175 : MidTree 4 := .split 2 23 node115 node174

private def node176 : MidTree 4 := .askAt 1 10 ![.empty, .empty, node114, node175]

private def node177 : MidTree 4 := .split 0 3 node128 node0

private def node178 : MidTree 4 := .split 3 49 node177 node177

private def node179 : MidTree 4 := .split 2 32 node178 node178

private def node180 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node181 : MidTree 4 := .split 2 32 node178 node180

private def node182 : MidTree 4 := .split 1 23 node179 node181

private def node183 : MidTree 4 := .split 0 7 node182 node0

private def node184 : MidTree 4 := .split 2 44 node178 node178

private def node185 : MidTree 4 := .split 1 23 node184 node180

private def node186 : MidTree 4 := .split 0 7 node185 node0

private def node187 : MidTree 4 := .split 2 38 node183 node186

private def node188 : MidTree 4 := .split 1 37 node181 node181

private def node189 : MidTree 4 := .split 0 7 node188 node0

private def node190 : MidTree 4 := .split 0 7 node180 node0

private def node191 : MidTree 4 := .split 2 38 node189 node190

private def node192 : MidTree 4 := .split 1 30 node187 node191

private def node193 : MidTree 4 := .midState node192

private def node194 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, node193]

private def node195 : MidTree 4 := .endState node194

private def node196 : MidTree 4 := .midState node110

private def node197 : MidTree 4 := .askAt 1 3 ![node196, .empty, .empty, node9]

private def node198 : MidTree 4 := .askAt 2 4 ![.empty, .empty, .empty, node125]

private def node199 : MidTree 4 := .split 2 27 node197 node198

private def node200 : MidTree 4 := .split 3 28 node38 node0

private def node201 : MidTree 4 := .split 1 26 node200 node200

private def node202 : MidTree 4 := .split 2 20 node201 node201

private def node203 : MidTree 4 := .split 2 20 node200 node200

private def node204 : MidTree 4 := .split 1 30 node202 node203

private def node205 : MidTree 4 := .split 3 24 node116 node204

private def node206 : MidTree 4 := .split 2 30 node201 node201

private def node207 : MidTree 4 := .split 2 30 node200 node200

private def node208 : MidTree 4 := .split 1 30 node206 node207

private def node209 : MidTree 4 := .split 3 24 node2 node208

private def node210 : MidTree 4 := .split 2 25 node205 node209

private def node211 : MidTree 4 := .split 3 32 node210 node0

private def node212 : MidTree 4 := .midState node211

private def node213 : MidTree 4 := .askAt 1 3 ![node212, .empty, .empty, node9]

private def node214 : MidTree 4 := .split 2 27 node213 node198

private def node215 : MidTree 4 := .split 3 29 node199 node214

private def node216 : MidTree 4 := .split 2 25 node110 node110

private def node217 : MidTree 4 := .split 0 7 node216 node216

private def node218 : MidTree 4 := .split 1 30 node217 node217

private def node219 : MidTree 4 := .split 0 7 node110 node110

private def node220 : MidTree 4 := .split 1 30 node219 node219

private def node221 : MidTree 4 := .split 2 27 node218 node220

private def node222 : MidTree 4 := .split 3 29 node221 node0

private def node223 : MidTree 4 := .split 0 4 node215 node222

private def node224 : MidTree 4 := .split 2 20 node118 node118

private def node225 : MidTree 4 := .split 1 30 node224 node224

private def node226 : MidTree 4 := .split 3 29 node225 node0

private def node227 : MidTree 4 := .split 2 30 node118 node118

private def node228 : MidTree 4 := .split 1 30 node227 node227

private def node229 : MidTree 4 := .split 3 29 node228 node0

private def node230 : MidTree 4 := .split 2 25 node226 node229

private def node231 : MidTree 4 := .split 3 37 node230 node0

private def node232 : MidTree 4 := .midState node231

private def node233 : MidTree 4 := .askAt 1 3 ![node232, .empty, .empty, .empty]

private def node234 : MidTree 4 := .split 2 27 node233 node128

private def node235 : MidTree 4 := .split 0 4 node234 node0

private def node236 : MidTree 4 := .split 3 34 node223 node235

private def node237 : MidTree 4 := .midState node236

private def node238 : MidTree 4 := .split 1 26 node137 node144

private def node239 : MidTree 4 := .split 2 29 node238 node132

private def node240 : MidTree 4 := .split 0 5 node239 node0

private def node241 : MidTree 4 := .split 1 34 node154 node159

private def node242 : MidTree 4 := .split 2 29 node241 node132

private def node243 : MidTree 4 := .split 0 5 node242 node0

private def node244 : MidTree 4 := .split 1 30 node240 node243

private def node245 : MidTree 4 := .endState node244

private def node246 : MidTree 4 := .split 2 24 node237 node245

private def node247 : MidTree 4 := .split 2 44 node166 node166

private def node248 : MidTree 4 := .endState node247

private def node249 : MidTree 4 := .split 2 34 node246 node248

private def node250 : MidTree 4 := .askAt 1 19 ![.empty, .empty, node195, node249]

private def node251 : MidTree 4 := .split 2 30 node176 node250

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .ask 15 ![.empty, node252, node125, .empty]

private def node254 : MidTree 4 := .endState node253

private def node255 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node254]

private def node256 : MidTree 4 := .endState node255

private def node257 : MidTree 4 := .ask 19 ![.empty, .empty, node111, node91]

private def node258 : MidTree 4 := .endState node257

private def node259 : MidTree 4 := .endState node120

private def node260 : MidTree 4 := .ask 13 ![.empty, node258, node259, node91]

private def node261 : MidTree 4 := .endState node260

private def node262 : MidTree 4 := .split 1 18 node129 node132

private def node263 : MidTree 4 := .split 3 47 node262 node262

private def node264 : MidTree 4 := .split 2 29 node263 node263

private def node265 : MidTree 4 := .split 0 2 node127 node264

private def node266 : MidTree 4 := .split 1 20 node265 node132

private def node267 : MidTree 4 := .split 3 52 node262 node262

private def node268 : MidTree 4 := .split 2 29 node267 node267

private def node269 : MidTree 4 := .split 0 2 node127 node268

private def node270 : MidTree 4 := .split 1 20 node269 node132

private def node271 : MidTree 4 := .split 3 49 node266 node270

private def node272 : MidTree 4 := .split 2 35 node263 node263

private def node273 : MidTree 4 := .split 0 2 node127 node272

private def node274 : MidTree 4 := .split 1 20 node273 node132

private def node275 : MidTree 4 := .split 2 35 node267 node267

private def node276 : MidTree 4 := .split 0 2 node127 node275

private def node277 : MidTree 4 := .split 1 20 node276 node132

private def node278 : MidTree 4 := .split 3 49 node274 node277

private def node279 : MidTree 4 := .split 2 32 node271 node278

private def node280 : MidTree 4 := .split 0 5 node279 node0

private def node281 : MidTree 4 := .split 1 23 node280 node165

private def node282 : MidTree 4 := .split 2 41 node263 node263

private def node283 : MidTree 4 := .split 0 2 node127 node282

private def node284 : MidTree 4 := .split 1 20 node283 node132

private def node285 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node286 : MidTree 4 := .split 1 18 node285 node132

private def node287 : MidTree 4 := .split 3 52 node262 node286

private def node288 : MidTree 4 := .split 2 41 node267 node287

private def node289 : MidTree 4 := .split 0 2 node127 node288

private def node290 : MidTree 4 := .split 1 20 node289 node132

private def node291 : MidTree 4 := .split 3 49 node284 node290

private def node292 : MidTree 4 := .split 2 47 node263 node263

private def node293 : MidTree 4 := .split 0 2 node127 node292

private def node294 : MidTree 4 := .split 1 20 node293 node132

private def node295 : MidTree 4 := .split 2 47 node287 node287

private def node296 : MidTree 4 := .split 0 2 node127 node295

private def node297 : MidTree 4 := .split 1 20 node296 node132

private def node298 : MidTree 4 := .split 3 49 node294 node297

private def node299 : MidTree 4 := .split 2 44 node291 node298

private def node300 : MidTree 4 := .split 0 5 node299 node0

private def node301 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node302 : MidTree 4 := .split 1 23 node300 node301

private def node303 : MidTree 4 := .split 2 38 node281 node302

private def node304 : MidTree 4 := .split 0 11 node303 node0

private def node305 : MidTree 4 := .split 1 37 node165 node165

private def node306 : MidTree 4 := .split 2 38 node305 node301

private def node307 : MidTree 4 := .split 0 11 node306 node0

private def node308 : MidTree 4 := .split 1 30 node304 node307

private def node309 : MidTree 4 := .midState node308

private def node310 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, node309]

private def node311 : MidTree 4 := .endState node310

private def node312 : MidTree 4 := .split 1 24 node203 node203

private def node313 : MidTree 4 := .split 3 31 node312 node0

private def node314 : MidTree 4 := .split 2 32 node200 node200

private def node315 : MidTree 4 := .split 1 24 node314 node314

private def node316 : MidTree 4 := .split 3 31 node315 node0

private def node317 : MidTree 4 := .split 2 26 node313 node316

private def node318 : MidTree 4 := .split 1 36 node200 node200

private def node319 : MidTree 4 := .split 2 20 node318 node318

private def node320 : MidTree 4 := .split 3 31 node319 node0

private def node321 : MidTree 4 := .split 1 36 node314 node314

private def node322 : MidTree 4 := .split 3 31 node321 node0

private def node323 : MidTree 4 := .split 2 26 node320 node322

private def node324 : MidTree 4 := .split 1 30 node317 node323

private def node325 : MidTree 4 := .split 3 38 node324 node0

private def node326 : MidTree 4 := .midState node325

private def node327 : MidTree 4 := .askAt 1 3 ![node326, .empty, .empty, .empty]

private def node328 : MidTree 4 := .split 1 30 node129 node129

private def node329 : MidTree 4 := .split 2 30 node327 node328

private def node330 : MidTree 4 := .split 0 9 node329 node0

private def node331 : MidTree 4 := .split 2 46 node328 node328

private def node332 : MidTree 4 := .split 0 9 node331 node0

private def node333 : MidTree 4 := .split 2 38 node330 node332

private def node334 : MidTree 4 := .endState node333

private def node335 : MidTree 4 := .ask 19 ![.empty, .empty, node311, node334]

private def node336 : MidTree 4 := .split 2 38 node38 node335

private def node337 : MidTree 4 := .ask 19 ![.empty, .empty, node259, node91]

private def node338 : MidTree 4 := .split 0 16 node336 node337

private def node339 : MidTree 4 := .endState node338

private def node340 : MidTree 4 := .ask 15 ![node261, node339, node112, .empty]

private def node341 : MidTree 4 := .endState node340

private def node342 : MidTree 4 := .ask 0 ![node256, .empty, .empty, node341]

private def node343 : MidTree 4 := .split 1 27 node109 node342

private def node344 : MidTree 4 := .ask 13 ![.empty, .empty, node111, node91]

private def node345 : MidTree 4 := .endState node344

private def node346 : MidTree 4 := .ask 17 ![.empty, node345, node111, node91]

private def node347 : MidTree 4 := .endState node346

private def node348 : MidTree 4 := .ask 19 ![node347, .empty, .empty, node91]

private def node349 : MidTree 4 := .ask 15 ![.empty, node258, node111, node91]

private def node350 : MidTree 4 := .endState node349

private def node351 : MidTree 4 := .ask 13 ![node350, node258, .empty, node91]

private def node352 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node353 : MidTree 4 := .split 0 31 node39 node39

private def node354 : MidTree 4 := .split 1 28 node353 node353

private def node355 : MidTree 4 := .split 3 31 node354 node0

private def node356 : MidTree 4 := .split 3 20 node38 node355

private def node357 : MidTree 4 := .endState node356

private def node358 : MidTree 4 := .ask 19 ![.empty, .empty, node357, node91]

private def node359 : MidTree 4 := .midState node358

private def node360 : MidTree 4 := .askAt 1 13 ![.empty, node359, .empty, node91]

private def node361 : MidTree 4 := .midState node92

private def node362 : MidTree 4 := .askAt 1 19 ![.empty, node361, .empty, .empty]

private def node363 : MidTree 4 := .split 0 32 node360 node362

private def node364 : MidTree 4 := .split 0 31 node110 node110

private def node365 : MidTree 4 := .split 1 28 node364 node364

private def node366 : MidTree 4 := .split 3 32 node365 node0

private def node367 : MidTree 4 := .split 3 21 node38 node366

private def node368 : MidTree 4 := .endState node367

private def node369 : MidTree 4 := .ask 19 ![.empty, .empty, node368, node91]

private def node370 : MidTree 4 := .midState node369

private def node371 : MidTree 4 := .askAt 1 13 ![.empty, node370, .empty, node91]

private def node372 : MidTree 4 := .split 0 32 node371 node362

private def node373 : MidTree 4 := .split 3 1 node363 node372

private def node374 : MidTree 4 := .split 1 29 node352 node373

private def node375 : MidTree 4 := .split 0 31 node200 node200

private def node376 : MidTree 4 := .split 1 28 node375 node375

private def node377 : MidTree 4 := .split 3 34 node376 node0

private def node378 : MidTree 4 := .split 3 22 node38 node377

private def node379 : MidTree 4 := .endState node378

private def node380 : MidTree 4 := .ask 19 ![.empty, .empty, node379, node91]

private def node381 : MidTree 4 := .midState node380

private def node382 : MidTree 4 := .askAt 1 13 ![.empty, node381, .empty, node91]

private def node383 : MidTree 4 := .split 0 32 node382 node362

private def node384 : MidTree 4 := .split 1 29 node352 node383

private def node385 : MidTree 4 := .split 3 3 node374 node384

private def node386 : MidTree 4 := .split 1 29 node353 node353

private def node387 : MidTree 4 := .split 3 31 node386 node0

private def node388 : MidTree 4 := .split 3 20 node38 node387

private def node389 : MidTree 4 := .endState node388

private def node390 : MidTree 4 := .ask 19 ![.empty, .empty, node389, node91]

private def node391 : MidTree 4 := .midState node390

private def node392 : MidTree 4 := .askAt 1 13 ![.empty, node391, .empty, node91]

private def node393 : MidTree 4 := .split 0 32 node392 node362

private def node394 : MidTree 4 := .split 1 29 node364 node364

private def node395 : MidTree 4 := .split 3 32 node394 node0

private def node396 : MidTree 4 := .split 3 21 node38 node395

private def node397 : MidTree 4 := .endState node396

private def node398 : MidTree 4 := .ask 19 ![.empty, .empty, node397, node91]

private def node399 : MidTree 4 := .midState node398

private def node400 : MidTree 4 := .askAt 1 13 ![.empty, node399, .empty, node91]

private def node401 : MidTree 4 := .split 0 32 node400 node362

private def node402 : MidTree 4 := .split 3 1 node393 node401

private def node403 : MidTree 4 := .split 1 29 node375 node375

private def node404 : MidTree 4 := .split 3 34 node403 node0

private def node405 : MidTree 4 := .split 3 22 node38 node404

private def node406 : MidTree 4 := .endState node405

private def node407 : MidTree 4 := .ask 19 ![.empty, .empty, node406, node91]

private def node408 : MidTree 4 := .midState node407

private def node409 : MidTree 4 := .askAt 1 13 ![.empty, node408, .empty, node91]

private def node410 : MidTree 4 := .split 0 32 node409 node362

private def node411 : MidTree 4 := .split 3 3 node402 node410

private def node412 : MidTree 4 := .split 1 31 node385 node411

private def node413 : MidTree 4 := .split 0 30 node351 node412

private def node414 : MidTree 4 := .ask 13 ![node350, .empty, .empty, node91]

private def node415 : MidTree 4 := .split 1 34 node413 node414

private def node416 : MidTree 4 := .split 1 23 node40 node40

private def node417 : MidTree 4 := .split 3 29 node416 node0

private def node418 : MidTree 4 := .split 0 34 node39 node39

private def node419 : MidTree 4 := .split 1 23 node418 node418

private def node420 : MidTree 4 := .split 3 29 node419 node0

private def node421 : MidTree 4 := .split 0 31 node417 node420

private def node422 : MidTree 4 := .split 1 33 node40 node40

private def node423 : MidTree 4 := .split 3 29 node422 node0

private def node424 : MidTree 4 := .split 1 33 node418 node418

private def node425 : MidTree 4 := .split 3 29 node424 node0

private def node426 : MidTree 4 := .split 0 31 node423 node425

private def node427 : MidTree 4 := .split 1 28 node421 node426

private def node428 : MidTree 4 := .split 3 35 node427 node0

private def node429 : MidTree 4 := .split 3 23 node38 node428

private def node430 : MidTree 4 := .endState node429

private def node431 : MidTree 4 := .ask 19 ![.empty, .empty, node430, node91]

private def node432 : MidTree 4 := .midState node431

private def node433 : MidTree 4 := .askAt 1 13 ![.empty, node432, .empty, node91]

private def node434 : MidTree 4 := .split 0 32 node433 node362

private def node435 : MidTree 4 := .split 0 28 node200 node200

private def node436 : MidTree 4 := .split 1 23 node435 node435

private def node437 : MidTree 4 := .split 3 31 node436 node0

private def node438 : MidTree 4 := .split 1 23 node200 node200

private def node439 : MidTree 4 := .split 3 31 node438 node0

private def node440 : MidTree 4 := .split 0 31 node437 node439

private def node441 : MidTree 4 := .split 1 33 node435 node435

private def node442 : MidTree 4 := .split 3 31 node441 node0

private def node443 : MidTree 4 := .split 1 33 node200 node200

private def node444 : MidTree 4 := .split 3 31 node443 node0

private def node445 : MidTree 4 := .split 0 31 node442 node444

private def node446 : MidTree 4 := .split 1 28 node440 node445

private def node447 : MidTree 4 := .split 3 37 node446 node0

private def node448 : MidTree 4 := .split 3 24 node38 node447

private def node449 : MidTree 4 := .endState node448

private def node450 : MidTree 4 := .ask 19 ![.empty, .empty, node449, node91]

private def node451 : MidTree 4 := .midState node450

private def node452 : MidTree 4 := .askAt 1 13 ![.empty, node451, .empty, node91]

private def node453 : MidTree 4 := .split 0 32 node452 node362

private def node454 : MidTree 4 := .split 3 8 node434 node453

private def node455 : MidTree 4 := .split 1 29 node352 node454

private def node456 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node91]

private def node457 : MidTree 4 := .endState node39

private def node458 : MidTree 4 := .ask 19 ![.empty, .empty, node457, node91]

private def node459 : MidTree 4 := .midState node458

private def node460 : MidTree 4 := .askAt 1 13 ![.empty, node459, .empty, node91]

private def node461 : MidTree 4 := .askAt 1 19 ![.empty, node361, .empty, node91]

private def node462 : MidTree 4 := .split 0 32 node460 node461

private def node463 : MidTree 4 := .split 1 29 node456 node462

private def node464 : MidTree 4 := .split 3 10 node455 node463

private def node465 : MidTree 4 := .split 1 25 node40 node40

private def node466 : MidTree 4 := .split 3 29 node465 node0

private def node467 : MidTree 4 := .split 1 25 node418 node418

private def node468 : MidTree 4 := .split 3 29 node467 node0

private def node469 : MidTree 4 := .split 0 31 node466 node468

private def node470 : MidTree 4 := .split 1 29 node469 node426

private def node471 : MidTree 4 := .split 3 35 node470 node0

private def node472 : MidTree 4 := .split 3 23 node38 node471

private def node473 : MidTree 4 := .endState node472

private def node474 : MidTree 4 := .ask 19 ![.empty, .empty, node473, node91]

private def node475 : MidTree 4 := .midState node474

private def node476 : MidTree 4 := .askAt 1 13 ![.empty, node475, .empty, node91]

private def node477 : MidTree 4 := .split 0 32 node476 node362

private def node478 : MidTree 4 := .split 1 25 node435 node435

private def node479 : MidTree 4 := .split 3 31 node478 node0

private def node480 : MidTree 4 := .split 1 25 node200 node200

private def node481 : MidTree 4 := .split 3 31 node480 node0

private def node482 : MidTree 4 := .split 0 31 node479 node481

private def node483 : MidTree 4 := .split 1 29 node482 node445

private def node484 : MidTree 4 := .split 3 37 node483 node0

private def node485 : MidTree 4 := .split 3 24 node38 node484

private def node486 : MidTree 4 := .endState node485

private def node487 : MidTree 4 := .ask 19 ![.empty, .empty, node486, node91]

private def node488 : MidTree 4 := .midState node487

private def node489 : MidTree 4 := .askAt 1 13 ![.empty, node488, .empty, node91]

private def node490 : MidTree 4 := .split 0 32 node489 node362

private def node491 : MidTree 4 := .split 3 8 node477 node490

private def node492 : MidTree 4 := .split 3 10 node491 node462

private def node493 : MidTree 4 := .split 1 31 node464 node492

private def node494 : MidTree 4 := .split 0 30 node351 node493

private def node495 : MidTree 4 := .split 1 34 node494 node414

private def node496 : MidTree 4 := .split 3 6 node415 node495

private def node497 : MidTree 4 := .ask 19 ![.empty, node345, node111, node91]

private def node498 : MidTree 4 := .endState node497

private def node499 : MidTree 4 := .ask 17 ![node498, node345, .empty, node91]

private def node500 : MidTree 4 := .split 0 33 node496 node499

private def node501 : MidTree 4 := .ask 16 ![node361, .empty, .empty, node91]

private def node502 : MidTree 4 := .split 1 40 node500 node501

private def node503 : MidTree 4 := .ask 17 ![.empty, node345, .empty, node91]

private def node504 : MidTree 4 := .split 0 40 node502 node503

private def node505 : MidTree 4 := .midState node257

private def node506 : MidTree 4 := .askAt 1 13 ![.empty, node505, .empty, node91]

private def node507 : MidTree 4 := .split 0 32 node506 node461

private def node508 : MidTree 4 := .split 3 15 node507 node507

private def node509 : MidTree 4 := .split 1 29 node456 node508

private def node510 : MidTree 4 := .split 1 29 node456 node507

private def node511 : MidTree 4 := .split 3 17 node509 node510

private def node512 : MidTree 4 := .split 3 17 node508 node507

private def node513 : MidTree 4 := .split 1 31 node511 node512

private def node514 : MidTree 4 := .split 0 30 node351 node513

private def node515 : MidTree 4 := .split 1 34 node514 node414

private def node516 : MidTree 4 := .split 3 22 node507 node507

private def node517 : MidTree 4 := .split 1 29 node456 node516

private def node518 : MidTree 4 := .split 3 24 node517 node510

private def node519 : MidTree 4 := .split 3 24 node516 node507

private def node520 : MidTree 4 := .split 1 31 node518 node519

private def node521 : MidTree 4 := .split 0 30 node351 node520

private def node522 : MidTree 4 := .split 1 34 node521 node414

private def node523 : MidTree 4 := .split 3 20 node515 node522

private def node524 : MidTree 4 := .split 0 33 node523 node499

private def node525 : MidTree 4 := .split 1 40 node524 node501

private def node526 : MidTree 4 := .split 0 40 node525 node503

private def node527 : MidTree 4 := .split 3 13 node504 node526

private def node528 : MidTree 4 := .split 1 27 node348 node527

private def node529 : MidTree 4 := .split 0 26 node343 node528

private def node530 : MidTree 4 := .ask 0 ![node256, .empty, .empty, .empty]

private def node531 : MidTree 4 := .split 1 27 node109 node530

private def node532 : MidTree 4 := .split 0 26 node531 node0

private def node533 : MidTree 4 := .split 3 27 node529 node532

private def node534 : MidTree 4 := .endState node533

private def node535 : MidTree 4 := .ask 14 ![node111, .empty, .empty, node112]

private def node536 : MidTree 4 := .endState node535

private def node537 : MidTree 4 := .split 0 26 node39 node39

private def node538 : MidTree 4 := .split 1 5 node537 node537

private def node539 : MidTree 4 := .split 3 22 node38 node538

private def node540 : MidTree 4 := .split 1 5 node418 node418

private def node541 : MidTree 4 := .split 3 22 node38 node540

private def node542 : MidTree 4 := .split 0 30 node539 node541

private def node543 : MidTree 4 := .split 1 15 node537 node537

private def node544 : MidTree 4 := .split 3 22 node38 node543

private def node545 : MidTree 4 := .split 1 15 node418 node418

private def node546 : MidTree 4 := .split 3 22 node38 node545

private def node547 : MidTree 4 := .split 0 30 node544 node546

private def node548 : MidTree 4 := .split 1 10 node542 node547

private def node549 : MidTree 4 := .split 3 14 node38 node548

private def node550 : MidTree 4 := .endState node549

private def node551 : MidTree 4 := .ask 19 ![.empty, .empty, node550, .empty]

private def node552 : MidTree 4 := .split 0 34 node12 node12

private def node553 : MidTree 4 := .split 1 5 node552 node552

private def node554 : MidTree 4 := .split 0 37 node553 node53

private def node555 : MidTree 4 := .split 3 22 node11 node554

private def node556 : MidTree 4 := .split 1 15 node552 node552

private def node557 : MidTree 4 := .split 0 37 node556 node56

private def node558 : MidTree 4 := .split 3 22 node11 node557

private def node559 : MidTree 4 := .split 1 10 node555 node558

private def node560 : MidTree 4 := .split 3 14 node11 node559

private def node561 : MidTree 4 := .endState node560

private def node562 : MidTree 4 := .ask 15 ![.empty, .empty, node561, .empty]

private def node563 : MidTree 4 := .split 0 33 node551 node562

private def node564 : MidTree 4 := .split 1 10 node537 node537

private def node565 : MidTree 4 := .split 3 22 node38 node564

private def node566 : MidTree 4 := .split 1 10 node418 node418

private def node567 : MidTree 4 := .split 3 22 node38 node566

private def node568 : MidTree 4 := .split 0 30 node565 node567

private def node569 : MidTree 4 := .split 1 22 node537 node537

private def node570 : MidTree 4 := .split 3 22 node38 node569

private def node571 : MidTree 4 := .split 1 22 node418 node418

private def node572 : MidTree 4 := .split 3 22 node38 node571

private def node573 : MidTree 4 := .split 0 30 node570 node572

private def node574 : MidTree 4 := .split 1 16 node568 node573

private def node575 : MidTree 4 := .split 3 14 node38 node574

private def node576 : MidTree 4 := .endState node575

private def node577 : MidTree 4 := .ask 19 ![.empty, .empty, node576, .empty]

private def node578 : MidTree 4 := .split 1 10 node552 node552

private def node579 : MidTree 4 := .split 1 10 node12 node12

private def node580 : MidTree 4 := .split 0 37 node578 node579

private def node581 : MidTree 4 := .split 3 22 node11 node580

private def node582 : MidTree 4 := .split 1 22 node552 node552

private def node583 : MidTree 4 := .split 0 37 node582 node80

private def node584 : MidTree 4 := .split 3 22 node11 node583

private def node585 : MidTree 4 := .split 1 16 node581 node584

private def node586 : MidTree 4 := .split 3 14 node11 node585

private def node587 : MidTree 4 := .endState node586

private def node588 : MidTree 4 := .ask 15 ![.empty, .empty, node587, .empty]

private def node589 : MidTree 4 := .split 0 33 node577 node588

private def node590 : MidTree 4 := .split 1 12 node563 node589

private def node591 : MidTree 4 := .split 0 33 node551 node92

private def node592 : MidTree 4 := .split 1 12 node591 node589

private def node593 : MidTree 4 := .split 2 41 node590 node592

private def node594 : MidTree 4 := .split 0 41 node13 node13

private def node595 : MidTree 4 := .split 0 41 node15 node15

private def node596 : MidTree 4 := .split 1 7 node594 node595

private def node597 : MidTree 4 := .split 3 22 node116 node596

private def node598 : MidTree 4 := .split 1 4 node39 node39

private def node599 : MidTree 4 := .split 0 49 node598 node598

private def node600 : MidTree 4 := .split 1 11 node39 node39

private def node601 : MidTree 4 := .split 0 49 node600 node600

private def node602 : MidTree 4 := .split 1 7 node599 node601

private def node603 : MidTree 4 := .split 3 22 node38 node602

private def node604 : MidTree 4 := .split 0 45 node597 node603

private def node605 : MidTree 4 := .split 0 41 node24 node24

private def node606 : MidTree 4 := .split 0 41 node12 node12

private def node607 : MidTree 4 := .split 1 21 node605 node606

private def node608 : MidTree 4 := .split 3 22 node116 node607

private def node609 : MidTree 4 := .split 1 18 node39 node39

private def node610 : MidTree 4 := .split 0 49 node609 node609

private def node611 : MidTree 4 := .split 0 49 node39 node39

private def node612 : MidTree 4 := .split 1 21 node610 node611

private def node613 : MidTree 4 := .split 3 22 node38 node612

private def node614 : MidTree 4 := .split 0 45 node608 node613

private def node615 : MidTree 4 := .split 1 14 node604 node614

private def node616 : MidTree 4 := .split 3 14 node38 node615

private def node617 : MidTree 4 := .endState node616

private def node618 : MidTree 4 := .ask 15 ![.empty, .empty, node617, .empty]

private def node619 : MidTree 4 := .split 0 40 node593 node618

private def node620 : MidTree 4 := .split 2 27 node38 node619

private def node621 : MidTree 4 := .split 0 26 node10 node620

private def node622 : MidTree 4 := .endState node621

private def node623 : MidTree 4 := .ask 2 ![node7, .empty, node536, node622]

private def node624 : MidTree 4 := .endState node623

private def node625 : MidTree 4 := .split 1 27 node200 node200

private def node626 : MidTree 4 := .endState node625

private def node627 : MidTree 4 := .split 1 28 node118 node118

private def node628 : MidTree 4 := .split 1 28 node120 node120

private def node629 : MidTree 4 := .split 2 29 node627 node628

private def node630 : MidTree 4 := .split 3 31 node629 node0

private def node631 : MidTree 4 := .midState node630

private def node632 : MidTree 4 := .askAt 2 4 ![node631, .empty, .empty, node125]

private def node633 : MidTree 4 := .split 2 34 node142 node142

private def node634 : MidTree 4 := .midState node633

private def node635 : MidTree 4 := .askAt 1 26 ![.empty, .empty, .empty, node634]

private def node636 : MidTree 4 := .split 2 31 node632 node635

private def node637 : MidTree 4 := .split 3 27 node38 node636

private def node638 : MidTree 4 := .split 0 7 node637 node110

private def node639 : MidTree 4 := .split 3 20 node2 node638

private def node640 : MidTree 4 := .midState node639

private def node641 : MidTree 4 := .split 2 33 node117 node640

private def node642 : MidTree 4 := .split 0 20 node110 node110

private def node643 : MidTree 4 := .split 2 25 node642 node642

private def node644 : MidTree 4 := .split 3 20 node2 node643

private def node645 : MidTree 4 := .midState node644

private def node646 : MidTree 4 := .split 0 13 node641 node645

private def node647 : MidTree 4 := .split 2 22 node115 node646

private def node648 : MidTree 4 := .split 0 32 node110 node110

private def node649 : MidTree 4 := .split 2 9 node648 node648

private def node650 : MidTree 4 := .split 3 20 node8 node649

private def node651 : MidTree 4 := .split 0 46 node110 node110

private def node652 : MidTree 4 := .split 2 9 node651 node651

private def node653 : MidTree 4 := .split 3 20 node38 node652

private def node654 : MidTree 4 := .split 0 39 node650 node653

private def node655 : MidTree 4 := .split 2 27 node648 node648

private def node656 : MidTree 4 := .split 3 20 node2 node655

private def node657 : MidTree 4 := .split 2 27 node651 node651

private def node658 : MidTree 4 := .split 3 20 node38 node657

private def node659 : MidTree 4 := .split 0 39 node656 node658

private def node660 : MidTree 4 := .split 2 18 node654 node659

private def node661 : MidTree 4 := .midState node660

private def node662 : MidTree 4 := .split 0 26 node647 node661

private def node663 : MidTree 4 := .askAt 1 10 ![node196, .empty, node114, node662]

private def node664 : MidTree 4 := .endState node663

private def node665 : MidTree 4 := .ask 14 ![node626, node664, .empty, node112]

private def node666 : MidTree 4 := .endState node665

private def node667 : MidTree 4 := .ask 6 ![node91, node624, node666, .empty]

private def node668 : MidTree 4 := .endState node667

private def node669 : MidTree 4 := .ask 27 ![.empty, .empty, node534, node668]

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
private theorem piece0 : checked node1 4 (some (2,![(0,31),(1,39),(33,54),(29,47)])) ![(12,12),(1,43),(23,54),(13,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node7 3 (some (0,![(0,37),(7,17),(11,54),(0,54)])) ![(4,4),(5,19),(7,54),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node8 3 none ![(0,37),(5,19),(7,30),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node10 3 none ![(0,18),(5,19),(31,54),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node11 2 none ![(15,31),(1,27),(32,32),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node23 2 none ![(15,31),(1,14),(32,32),(15,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node33 2 none ![(15,31),(15,27),(32,32),(15,29)] := by decide

private theorem piece7 : checked node34 2 none ![(15,31),(1,27),(32,32),(15,29)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

private theorem piece8 : checked node35 2 none ![(15,31),(1,27),(32,32),(0,29)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

private theorem piece9 : checked node36 2 (some (0,![(15,31),(1,25),(19,53),(0,21)])) ![(15,31),(1,27),(32,32),(0,29)] := endPiece (transfer piece8 (by decide) (by decide))

private theorem piece10 : checked node37 3 none ![(19,28),(5,19),(31,42),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece9 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece11 : checked node64 3 none ![(29,37),(5,12),(31,42),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece12 : checked node88 3 none ![(29,37),(13,19),(31,42),(4,4)] := by decide

private theorem piece13 : checked node89 3 none ![(29,37),(5,19),(31,42),(4,4)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

private theorem piece14 : checked node90 3 none ![(19,37),(5,19),(31,42),(4,4)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

private theorem piece15 : checked node36 2 (some (0,![(15,31),(1,25),(31,54),(0,21)])) ![(15,31),(1,27),(32,32),(0,29)] := endPiece (transfer piece8 (by decide) (by decide))

private theorem piece16 : checked node37 3 none ![(19,28),(5,19),(43,54),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece15 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece17 : checked node93 3 none ![(29,37),(5,12),(43,48),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node95 3 none ![(29,37),(5,12),(49,54),(4,4)] := by decide

private theorem piece19 : checked node96 3 none ![(29,37),(5,12),(43,54),(4,4)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece20 : checked node87 3 none ![(29,37),(13,19),(43,48),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece21 : checked node97 3 none ![(29,37),(13,19),(49,54),(4,4)] := by decide

private theorem piece22 : checked node98 3 none ![(29,37),(13,19),(43,54),(4,4)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

private theorem piece23 : checked node99 3 none ![(29,37),(5,19),(43,54),(4,4)] := splitPiece (transfer piece19 (by decide) (by decide)) (transfer piece22 (by decide) (by decide))

private theorem piece24 : checked node100 3 none ![(19,37),(5,19),(43,54),(4,4)] := splitPiece (transfer piece16 (by decide) (by decide)) (transfer piece23 (by decide) (by decide))

private theorem piece25 : checked node101 3 none ![(19,37),(5,19),(31,54),(4,4)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node102 3 none ![(0,37),(5,19),(31,54),(4,4)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

private theorem piece27 : checked node103 3 none ![(0,37),(5,19),(7,54),(4,4)] := splitPiece (transfer piece2 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node104 3 (some (0,![(0,37),(7,17),(11,54),(0,54)])) ![(0,37),(5,19),(7,54),(4,4)] := endPiece (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node105 4 none ![(0,33),(12,12),(23,54),(13,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece28 (by decide) (by decide)

private theorem piece30 : checked node106 4 (some (2,![(0,31),(1,39),(33,54),(29,47)])) ![(0,33),(12,12),(23,54),(13,54)] := endPiece (transfer piece29 (by decide) (by decide))

private theorem piece31 : checked node107 5 none ![(0,29),(1,35),(39,54),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece30 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece32 : checked node108 5 (some (0,![(0,29),(1,33),(43,54),(0,45)])) ![(0,29),(1,35),(39,54),(38,38)] := endPiece (transfer piece31 (by decide) (by decide))

private theorem piece33 : checked node109 6 none ![(0,26),(1,27),(54,54),(0,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece32 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece34 : checked node114 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(20,20),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece35 : checked node115 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(1,23),(20,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node117 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(24,34),(20,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node38 2 none ![(0,9),(27,33),(27,37),(7,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node38 2 none ![(0,9),(27,33),(27,37),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node126 2 none ![(0,9),(27,33),(27,32),(28,33)] := by decide

set_option maxHeartbeats 0 in
private theorem piece40 : checked node148 1 none ![(0,11),(23,30),(25,35),(41,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece41 : checked node163 1 none ![(0,11),(31,37),(25,35),(41,47)] := by decide

private theorem piece42 : checked node164 1 none ![(0,11),(23,37),(25,35),(41,47)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece43 : checked node166 1 none ![(0,11),(23,37),(36,45),(41,47)] := by decide

private theorem piece44 : checked node167 1 none ![(0,11),(23,37),(25,45),(41,47)] := splitPiece (transfer piece42 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node168 1 (some (1,![(0,11),(23,37),(25,45),(15,47)])) ![(0,13),(19,41),(17,53),(54,54)] := midPiece (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node169 2 none ![(0,9),(27,33),(33,37),(28,33)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece45 (by decide) (by decide)

private theorem piece47 : checked node170 2 none ![(0,9),(27,33),(27,37),(28,33)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node171 2 none ![(0,9),(27,33),(27,37),(21,33)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

private theorem piece49 : checked node172 2 none ![(0,9),(27,33),(27,37),(7,33)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece48 (by decide) (by decide))

private theorem piece50 : checked node173 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(35,45),(20,20)] := midPiece (transfer piece49 (by decide) (by decide))

private theorem piece51 : checked node174 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(24,45),(20,20)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece50 (by decide) (by decide))

private theorem piece52 : checked node175 2 (some (1,![(0,9),(27,33),(1,37),(0,43)])) ![(0,11),(23,37),(1,45),(20,20)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node176 3 none ![(0,7),(30,30),(7,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece34 (by decide) (by decide)
  · exact transfer piece52 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece54 : checked node195 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(38,38),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node215 2 none ![(0,4),(27,33),(23,31),(25,34)] := by decide

set_option maxHeartbeats 0 in
private theorem piece56 : checked node222 2 none ![(5,9),(27,33),(23,31),(25,34)] := by decide

private theorem piece57 : checked node223 2 none ![(0,9),(27,33),(23,31),(25,34)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node235 2 none ![(0,9),(27,33),(23,31),(35,43)] := by decide

private theorem piece59 : checked node236 2 none ![(0,9),(27,33),(23,31),(25,43)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node237 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(15,24),(38,38)] := midPiece (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node245 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(25,34),(38,38)] := by decide

private theorem piece62 : checked node246 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(15,34),(38,38)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece61 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece63 : checked node248 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(35,54),(38,38)] := by decide

private theorem piece64 : checked node249 2 (some (1,![(0,9),(27,33),(23,54),(0,43)])) ![(0,11),(23,37),(15,54),(38,38)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece63 (by decide) (by decide))

private theorem piece65 : checked node250 3 none ![(0,7),(30,30),(31,54),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece54 (by decide) (by decide)
  · exact transfer piece64 (by decide) (by decide)

private theorem piece66 : checked node251 3 none ![(0,7),(30,30),(7,54),(0,29)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node252 3 (some (0,![(0,7),(7,53),(11,54),(0,21)])) ![(0,7),(30,30),(7,54),(0,29)] := endPiece (transfer piece66 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece68 : checked node125 3 (some (0,![(0,7),(7,53),(11,54),(0,21)])) ![(0,7),(5,53),(30,30),(0,29)] := by decide

private theorem piece69 : checked node253 4 none ![(0,3),(13,53),(23,54),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece67 (by decide) (by decide)
  · exact transfer piece68 (by decide) (by decide)
  · trivial

private theorem piece70 : checked node254 4 (some (0,![(0,3),(15,53),(27,54),(0,54)])) ![(0,3),(13,53),(23,54),(4,4)] := endPiece (transfer piece69 (by decide) (by decide))

private theorem piece71 : checked node255 5 none ![(0,0),(21,53),(39,54),(0,53)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece70 (by decide) (by decide)

private theorem piece72 : checked node256 5 (some (0,![(0,29),(23,53),(43,54),(0,45)])) ![(0,0),(21,53),(39,54),(0,53)] := endPiece (transfer piece71 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece73 : checked node261 4 (some (0,![(0,33),(15,53),(27,54),(0,17)])) ![(30,30),(13,53),(23,54),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece74 : checked node38 4 none ![(0,16),(30,30),(23,38),(0,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece75 : checked node271 2 none ![(0,5),(17,23),(27,32),(45,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece76 : checked node278 2 none ![(0,5),(17,23),(33,38),(45,54)] := by decide

private theorem piece77 : checked node279 2 none ![(0,5),(17,23),(27,38),(45,54)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece78 : checked node0 2 none ![(6,11),(17,23),(27,38),(45,54)] := by decide

private theorem piece79 : checked node280 2 none ![(0,11),(17,23),(27,38),(45,54)] := splitPiece (transfer piece77 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece80 : checked node165 2 none ![(0,11),(24,30),(27,38),(45,54)] := by decide

private theorem piece81 : checked node281 2 none ![(0,11),(17,30),(27,38),(45,54)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node291 2 none ![(0,5),(17,23),(39,44),(45,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece83 : checked node298 2 none ![(0,5),(17,23),(45,49),(45,54)] := by decide

private theorem piece84 : checked node299 2 none ![(0,5),(17,23),(39,49),(45,54)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece85 : checked node0 2 none ![(6,11),(17,23),(39,49),(45,54)] := by decide

private theorem piece86 : checked node300 2 none ![(0,11),(17,23),(39,49),(45,54)] := splitPiece (transfer piece84 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece87 : checked node301 2 none ![(0,11),(24,30),(39,49),(45,54)] := by decide

private theorem piece88 : checked node302 2 none ![(0,11),(17,30),(39,49),(45,54)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

private theorem piece89 : checked node303 2 none ![(0,11),(17,30),(27,49),(45,54)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece88 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece90 : checked node0 2 none ![(12,23),(17,30),(27,49),(45,54)] := by decide

private theorem piece91 : checked node304 2 none ![(0,23),(17,30),(27,49),(45,54)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node307 2 none ![(0,23),(31,43),(27,49),(45,54)] := by decide

private theorem piece93 : checked node308 2 none ![(0,23),(17,43),(27,49),(45,54)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

private theorem piece94 : checked node309 2 (some (0,![(0,23),(17,43),(27,49),(0,54)])) ![(0,23),(15,45),(23,53),(54,54)] := midPiece (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node310 3 none ![(0,19),(23,37),(38,38),(0,51)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece94 (by decide) (by decide)

private theorem piece96 : checked node311 3 (some (0,![(0,19),(25,35),(27,54),(0,43)])) ![(0,19),(23,37),(38,38),(0,51)] := endPiece (transfer piece95 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece97 : checked node330 3 none ![(0,19),(23,37),(23,38),(38,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece98 : checked node332 3 none ![(0,19),(23,37),(39,54),(38,38)] := by decide

private theorem piece99 : checked node333 3 none ![(0,19),(23,37),(23,54),(38,38)] := splitPiece (transfer piece97 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node334 3 (some (0,![(0,19),(25,35),(27,54),(0,43)])) ![(0,19),(23,37),(23,54),(38,38)] := endPiece (transfer piece99 (by decide) (by decide))

private theorem piece101 : checked node335 4 none ![(0,16),(30,30),(39,54),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece96 (by decide) (by decide)
  · exact transfer piece100 (by decide) (by decide)

private theorem piece102 : checked node336 4 none ![(0,16),(30,30),(23,54),(0,25)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece101 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece103 : checked node337 4 none ![(17,33),(30,30),(23,54),(0,25)] := by decide

private theorem piece104 : checked node338 4 none ![(0,33),(30,30),(23,54),(0,25)] := splitPiece (transfer piece102 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

private theorem piece105 : checked node339 4 (some (0,![(0,33),(15,53),(27,54),(0,17)])) ![(0,33),(30,30),(23,54),(0,25)] := endPiece (transfer piece104 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece106 : checked node112 4 (some (0,![(0,33),(15,53),(27,54),(0,17)])) ![(0,33),(13,53),(30,30),(0,25)] := by decide

private theorem piece107 : checked node340 5 none ![(0,29),(21,53),(39,54),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece73 (by decide) (by decide)
  · exact transfer piece105 (by decide) (by decide)
  · exact transfer piece106 (by decide) (by decide)
  · trivial

private theorem piece108 : checked node341 5 (some (0,![(0,29),(23,53),(43,54),(0,45)])) ![(0,29),(21,53),(39,54),(0,0)] := endPiece (transfer piece107 (by decide) (by decide))

private theorem piece109 : checked node342 6 none ![(0,26),(28,53),(54,54),(0,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece72 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece108 (by decide) (by decide)

private theorem piece110 : checked node343 6 none ![(0,26),(1,53),(54,54),(0,27)] := splitPiece (transfer piece33 (by decide) (by decide)) (transfer piece109 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece111 : checked node348 6 none ![(27,53),(1,27),(54,54),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece112 : checked node351 6 none ![(27,30),(28,34),(54,54),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece113 : checked node374 6 none ![(31,33),(28,31),(54,54),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece114 : checked node384 6 none ![(31,33),(28,31),(54,54),(4,6)] := by decide

private theorem piece115 : checked node385 6 none ![(31,33),(28,31),(54,54),(0,6)] := splitPiece (transfer piece113 (by decide) (by decide)) (transfer piece114 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece116 : checked node402 6 none ![(31,33),(32,34),(54,54),(0,3)] := by decide

set_option maxHeartbeats 0 in
private theorem piece117 : checked node410 6 none ![(31,33),(32,34),(54,54),(4,6)] := by decide

private theorem piece118 : checked node411 6 none ![(31,33),(32,34),(54,54),(0,6)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node412 6 none ![(31,33),(28,34),(54,54),(0,6)] := splitPiece (transfer piece115 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node413 6 none ![(27,33),(28,34),(54,54),(0,6)] := splitPiece (transfer piece112 (by decide) (by decide)) (transfer piece119 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece121 : checked node414 6 none ![(27,33),(35,40),(54,54),(0,6)] := by decide

private theorem piece122 : checked node415 6 none ![(27,33),(28,40),(54,54),(0,6)] := splitPiece (transfer piece120 (by decide) (by decide)) (transfer piece121 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece123 : checked node351 6 none ![(27,30),(28,34),(54,54),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece124 : checked node352 6 none ![(31,33),(28,29),(54,54),(7,10)] := by decide

set_option maxHeartbeats 0 in
private theorem piece125 : checked node434 6 none ![(31,33),(30,31),(54,54),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece126 : checked node453 6 none ![(31,33),(30,31),(54,54),(9,10)] := by decide

private theorem piece127 : checked node454 6 none ![(31,33),(30,31),(54,54),(7,10)] := splitPiece (transfer piece125 (by decide) (by decide)) (transfer piece126 (by decide) (by decide))

private theorem piece128 : checked node455 6 none ![(31,33),(28,31),(54,54),(7,10)] := splitPiece (transfer piece124 (by decide) (by decide)) (transfer piece127 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece129 : checked node463 6 none ![(31,33),(28,31),(54,54),(11,13)] := by decide

private theorem piece130 : checked node464 6 none ![(31,33),(28,31),(54,54),(7,13)] := splitPiece (transfer piece128 (by decide) (by decide)) (transfer piece129 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece131 : checked node477 6 none ![(31,33),(32,34),(54,54),(7,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece132 : checked node490 6 none ![(31,33),(32,34),(54,54),(9,10)] := by decide

private theorem piece133 : checked node491 6 none ![(31,33),(32,34),(54,54),(7,10)] := splitPiece (transfer piece131 (by decide) (by decide)) (transfer piece132 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece134 : checked node462 6 none ![(31,33),(32,34),(54,54),(11,13)] := by decide

private theorem piece135 : checked node492 6 none ![(31,33),(32,34),(54,54),(7,13)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node493 6 none ![(31,33),(28,34),(54,54),(7,13)] := splitPiece (transfer piece130 (by decide) (by decide)) (transfer piece135 (by decide) (by decide))

private theorem piece137 : checked node494 6 none ![(27,33),(28,34),(54,54),(7,13)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece136 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece138 : checked node414 6 none ![(27,33),(35,40),(54,54),(7,13)] := by decide

private theorem piece139 : checked node495 6 none ![(27,33),(28,40),(54,54),(7,13)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece138 (by decide) (by decide))

private theorem piece140 : checked node496 6 none ![(27,33),(28,40),(54,54),(0,13)] := splitPiece (transfer piece122 (by decide) (by decide)) (transfer piece139 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece141 : checked node499 6 none ![(34,40),(28,40),(54,54),(0,13)] := by decide

private theorem piece142 : checked node500 6 none ![(27,40),(28,40),(54,54),(0,13)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece141 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece143 : checked node501 6 none ![(27,40),(41,53),(54,54),(0,13)] := by decide

private theorem piece144 : checked node502 6 none ![(27,40),(28,53),(54,54),(0,13)] := splitPiece (transfer piece142 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece145 : checked node503 6 none ![(41,53),(28,53),(54,54),(0,13)] := by decide

private theorem piece146 : checked node504 6 none ![(27,53),(28,53),(54,54),(0,13)] := splitPiece (transfer piece144 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece147 : checked node351 6 none ![(27,30),(28,34),(54,54),(14,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece148 : checked node511 6 none ![(31,33),(28,31),(54,54),(14,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece149 : checked node512 6 none ![(31,33),(32,34),(54,54),(14,20)] := by decide

private theorem piece150 : checked node513 6 none ![(31,33),(28,34),(54,54),(14,20)] := splitPiece (transfer piece148 (by decide) (by decide)) (transfer piece149 (by decide) (by decide))

private theorem piece151 : checked node514 6 none ![(27,33),(28,34),(54,54),(14,20)] := splitPiece (transfer piece147 (by decide) (by decide)) (transfer piece150 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece152 : checked node414 6 none ![(27,33),(35,40),(54,54),(14,20)] := by decide

private theorem piece153 : checked node515 6 none ![(27,33),(28,40),(54,54),(14,20)] := splitPiece (transfer piece151 (by decide) (by decide)) (transfer piece152 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece154 : checked node351 6 none ![(27,30),(28,34),(54,54),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece155 : checked node518 6 none ![(31,33),(28,31),(54,54),(21,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece156 : checked node519 6 none ![(31,33),(32,34),(54,54),(21,27)] := by decide

private theorem piece157 : checked node520 6 none ![(31,33),(28,34),(54,54),(21,27)] := splitPiece (transfer piece155 (by decide) (by decide)) (transfer piece156 (by decide) (by decide))

private theorem piece158 : checked node521 6 none ![(27,33),(28,34),(54,54),(21,27)] := splitPiece (transfer piece154 (by decide) (by decide)) (transfer piece157 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece159 : checked node414 6 none ![(27,33),(35,40),(54,54),(21,27)] := by decide

private theorem piece160 : checked node522 6 none ![(27,33),(28,40),(54,54),(21,27)] := splitPiece (transfer piece158 (by decide) (by decide)) (transfer piece159 (by decide) (by decide))

private theorem piece161 : checked node523 6 none ![(27,33),(28,40),(54,54),(14,27)] := splitPiece (transfer piece153 (by decide) (by decide)) (transfer piece160 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece162 : checked node499 6 none ![(34,40),(28,40),(54,54),(14,27)] := by decide

private theorem piece163 : checked node524 6 none ![(27,40),(28,40),(54,54),(14,27)] := splitPiece (transfer piece161 (by decide) (by decide)) (transfer piece162 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece164 : checked node501 6 none ![(27,40),(41,53),(54,54),(14,27)] := by decide

private theorem piece165 : checked node525 6 none ![(27,40),(28,53),(54,54),(14,27)] := splitPiece (transfer piece163 (by decide) (by decide)) (transfer piece164 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece166 : checked node503 6 none ![(41,53),(28,53),(54,54),(14,27)] := by decide

private theorem piece167 : checked node526 6 none ![(27,53),(28,53),(54,54),(14,27)] := splitPiece (transfer piece165 (by decide) (by decide)) (transfer piece166 (by decide) (by decide))

private theorem piece168 : checked node527 6 none ![(27,53),(28,53),(54,54),(0,27)] := splitPiece (transfer piece146 (by decide) (by decide)) (transfer piece167 (by decide) (by decide))

private theorem piece169 : checked node528 6 none ![(27,53),(1,53),(54,54),(0,27)] := splitPiece (transfer piece111 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

private theorem piece170 : checked node529 6 none ![(0,53),(1,53),(54,54),(0,27)] := splitPiece (transfer piece110 (by decide) (by decide)) (transfer piece169 (by decide) (by decide))

private theorem piece171 : checked node108 5 (some (0,![(0,29),(1,33),(43,54),(11,54)])) ![(0,29),(1,35),(39,54),(38,38)] := endPiece (transfer piece31 (by decide) (by decide))

private theorem piece172 : checked node109 6 none ![(0,26),(1,27),(54,54),(28,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece171 (by decide) (by decide)

private theorem piece173 : checked node255 5 none ![(0,0),(21,53),(39,54),(3,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece70 (by decide) (by decide)

private theorem piece174 : checked node256 5 (some (0,![(0,29),(23,53),(43,54),(11,54)])) ![(0,0),(21,53),(39,54),(3,54)] := endPiece (transfer piece173 (by decide) (by decide))

private theorem piece175 : checked node530 6 none ![(0,26),(28,53),(54,54),(28,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece174 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

private theorem piece176 : checked node531 6 none ![(0,26),(1,53),(54,54),(28,54)] := splitPiece (transfer piece172 (by decide) (by decide)) (transfer piece175 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece177 : checked node0 6 none ![(27,53),(1,53),(54,54),(28,54)] := by decide

private theorem piece178 : checked node532 6 none ![(0,53),(1,53),(54,54),(28,54)] := splitPiece (transfer piece176 (by decide) (by decide)) (transfer piece177 (by decide) (by decide))

private theorem piece179 : checked node533 6 none ![(0,53),(1,53),(54,54),(0,54)] := splitPiece (transfer piece170 (by decide) (by decide)) (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node534 6 (some (0,![(0,53),(1,53),(1,54),(0,54)])) ![(0,53),(1,53),(54,54),(0,54)] := endPiece (transfer piece179 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece181 : checked node91 5 (some (0,![(0,53),(1,53),(1,54),(37,54)])) ![(12,12),(1,53),(1,54),(29,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece182 : checked node7 4 (some (0,![(0,53),(7,17),(1,54),(11,54)])) ![(4,4),(5,19),(1,54),(3,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece183 : checked node536 4 (some (0,![(0,53),(7,17),(1,54),(11,54)])) ![(0,53),(5,19),(4,4),(3,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece184 : checked node10 4 none ![(0,26),(5,19),(1,54),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece185 : checked node38 4 none ![(27,53),(5,19),(1,27),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece186 : checked node551 4 none ![(27,33),(5,12),(28,41),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece187 : checked node562 4 none ![(34,40),(5,12),(28,41),(4,4)] := by decide

private theorem piece188 : checked node563 4 none ![(27,40),(5,12),(28,41),(4,4)] := splitPiece (transfer piece186 (by decide) (by decide)) (transfer piece187 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece189 : checked node577 4 none ![(27,33),(13,19),(28,41),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece190 : checked node588 4 none ![(34,40),(13,19),(28,41),(4,4)] := by decide

private theorem piece191 : checked node589 4 none ![(27,40),(13,19),(28,41),(4,4)] := splitPiece (transfer piece189 (by decide) (by decide)) (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node590 4 none ![(27,40),(5,19),(28,41),(4,4)] := splitPiece (transfer piece188 (by decide) (by decide)) (transfer piece191 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece193 : checked node591 4 none ![(27,40),(5,12),(42,54),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece194 : checked node577 4 none ![(27,33),(13,19),(42,54),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece195 : checked node588 4 none ![(34,40),(13,19),(42,54),(4,4)] := by decide

private theorem piece196 : checked node589 4 none ![(27,40),(13,19),(42,54),(4,4)] := splitPiece (transfer piece194 (by decide) (by decide)) (transfer piece195 (by decide) (by decide))

private theorem piece197 : checked node592 4 none ![(27,40),(5,19),(42,54),(4,4)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece196 (by decide) (by decide))

private theorem piece198 : checked node593 4 none ![(27,40),(5,19),(28,54),(4,4)] := splitPiece (transfer piece192 (by decide) (by decide)) (transfer piece197 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece199 : checked node38 3 none ![(37,53),(1,27),(30,30),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece200 : checked node604 3 none ![(37,53),(1,14),(30,30),(15,29)] := by decide

set_option maxHeartbeats 0 in
private theorem piece201 : checked node614 3 none ![(37,53),(15,27),(30,30),(15,29)] := by decide

private theorem piece202 : checked node615 3 none ![(37,53),(1,27),(30,30),(15,29)] := splitPiece (transfer piece200 (by decide) (by decide)) (transfer piece201 (by decide) (by decide))

private theorem piece203 : checked node616 3 none ![(37,53),(1,27),(30,30),(0,29)] := splitPiece (transfer piece199 (by decide) (by decide)) (transfer piece202 (by decide) (by decide))

private theorem piece204 : checked node617 3 (some (0,![(37,53),(1,25),(17,54),(0,21)])) ![(37,53),(1,27),(30,30),(0,29)] := endPiece (transfer piece203 (by decide) (by decide))

private theorem piece205 : checked node618 4 none ![(41,53),(5,19),(28,54),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece204 (by decide) (by decide)
  · trivial

private theorem piece206 : checked node619 4 none ![(27,53),(5,19),(28,54),(4,4)] := splitPiece (transfer piece198 (by decide) (by decide)) (transfer piece205 (by decide) (by decide))

private theorem piece207 : checked node620 4 none ![(27,53),(5,19),(1,54),(4,4)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece206 (by decide) (by decide))

private theorem piece208 : checked node621 4 none ![(0,53),(5,19),(1,54),(4,4)] := splitPiece (transfer piece184 (by decide) (by decide)) (transfer piece207 (by decide) (by decide))

private theorem piece209 : checked node622 4 (some (0,![(0,53),(7,17),(1,54),(11,54)])) ![(0,53),(5,19),(1,54),(4,4)] := endPiece (transfer piece208 (by decide) (by decide))

private theorem piece210 : checked node623 5 none ![(0,53),(12,12),(1,54),(29,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece182 (by decide) (by decide)
  · trivial
  · exact transfer piece183 (by decide) (by decide)
  · exact transfer piece209 (by decide) (by decide)

private theorem piece211 : checked node624 5 (some (0,![(0,53),(1,53),(1,54),(37,54)])) ![(0,53),(12,12),(1,54),(29,54)] := endPiece (transfer piece210 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece212 : checked node626 4 (some (0,![(0,53),(1,53),(1,23),(11,54)])) ![(28,28),(1,53),(1,27),(3,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece213 : checked node196 3 (some (1,![(0,53),(25,31),(1,35),(0,54)])) ![(20,20),(21,35),(1,43),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece214 : checked node114 3 (some (1,![(0,53),(25,31),(1,35),(0,54)])) ![(0,53),(21,35),(20,20),(0,54)] := by decide

set_option maxHeartbeats 0 in
private theorem piece215 : checked node647 3 (some (1,![(0,53),(25,31),(1,35),(0,54)])) ![(0,26),(21,35),(1,43),(20,20)] := by decide

set_option maxHeartbeats 0 in
private theorem piece216 : checked node661 3 (some (1,![(0,53),(25,31),(1,35),(0,54)])) ![(27,53),(21,35),(1,43),(20,20)] := by decide

private theorem piece217 : checked node662 3 (some (1,![(0,53),(25,31),(1,35),(0,54)])) ![(0,53),(21,35),(1,43),(20,20)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece216 (by decide) (by decide))

private theorem piece218 : checked node663 4 none ![(0,53),(28,28),(1,27),(3,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece213 (by decide) (by decide)
  · trivial
  · exact transfer piece214 (by decide) (by decide)
  · exact transfer piece217 (by decide) (by decide)

private theorem piece219 : checked node664 4 (some (0,![(0,53),(1,53),(1,23),(11,54)])) ![(0,53),(28,28),(1,27),(3,54)] := endPiece (transfer piece218 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece220 : checked node112 4 (some (0,![(0,53),(1,53),(1,23),(11,54)])) ![(0,53),(1,53),(1,27),(28,28)] := by decide

private theorem piece221 : checked node665 5 none ![(0,53),(1,53),(12,12),(29,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece212 (by decide) (by decide)
  · exact transfer piece219 (by decide) (by decide)
  · trivial
  · exact transfer piece220 (by decide) (by decide)

private theorem piece222 : checked node666 5 (some (0,![(0,53),(1,53),(1,54),(37,54)])) ![(0,53),(1,53),(12,12),(29,54)] := endPiece (transfer piece221 (by decide) (by decide))

private theorem piece223 : checked node667 6 none ![(0,53),(1,53),(1,54),(54,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece181 (by decide) (by decide)
  · exact transfer piece211 (by decide) (by decide)
  · exact transfer piece222 (by decide) (by decide)
  · trivial

private theorem piece224 : checked node668 6 (some (0,![(0,53),(1,53),(1,54),(0,54)])) ![(0,53),(1,53),(1,54),(54,54)] := endPiece (transfer piece223 (by decide) (by decide))

private theorem piece225 : checked node669 7 none ![(0,53),(1,53),(1,54),(0,54)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece180 (by decide) (by decide)
  · exact transfer piece224 (by decide) (by decide)

private theorem dead : checked node669 7 none (cap) := transfer piece225 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![12,24,48,78] : Fin 4 → ℝ) i) : 2*L ≤ 162*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<27) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node669 7 dead T (h.shift n0)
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
    U<(27/4:ℝ)*a ∨ U<(27/8:ℝ)*b ∨ U<(27/16:ℝ)*c ∨ U<(27/26:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/162) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric27

end Patrolling
