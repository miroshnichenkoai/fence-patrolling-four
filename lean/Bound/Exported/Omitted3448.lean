import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace Omitted3448

private def cap : CenteredBox 4 := ![(1,37),(0,38),(0,38),(0,38)]

def pos (i : Fin 1) (j : Fin 20) : ℕ :=
  (#[#[0,12,24,36,48,60,72,84,96,108,120,132,144,156,168,180,192,204,216,228]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[36,48,48,96]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[24,32,32,64]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[18,24,24,48]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,16,16,32]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost4 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[27,36,36,72]][i.val]! : Array ℕ)[j.val]!

private def lo4 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27]][i.val]! : Array ℕ)[j.val]!

private def hi4 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38,38,38,38,38,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost5 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[9,12,12,24]][i.val]! : Array ℕ)[j.val]!

private def lo5 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37],
    #[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37],
    #[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35]][i.val]! : Array ℕ)[j.val]!

private def hi5 (i : Fin 4) (j : Fin 39) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38],
    #[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38],
    #[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,38,38,38,38]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 5 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1],![cost0,cost4,cost5],![cost0,cost5,cost4]]

private def lo : Fin 5 → Fin 3 → Fin 4 → MetricCell 19 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1],![lo0,lo4,lo5],![lo0,lo5,lo4]]

private def hi : Fin 5 → Fin 3 → Fin 4 → MetricCell 19 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1],![hi0,hi4,hi5],![hi0,hi5,hi4]]

private def angle (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 5 → ℝ := ![2/3,1/2,1/3,3/4,1/4]

private def node0 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node3 : MidTree 4 := .split 3 21 node1 node2

private def node4 : MidTree 4 := .endState node3

private def node5 : MidTree 4 := .split 2 15 node0 node2

private def node6 : MidTree 4 := .midState node5

private def node7 : MidTree 4 := .askAt 4 4 ![.empty, .empty, node4, node6]

private def node8 : MidTree 4 := .split 3 19 node1 node7

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .split 1 15 node0 node2

private def node11 : MidTree 4 := .midState node10

private def node12 : MidTree 4 := .askAt 4 4 ![.empty, node4, .empty, node11]

private def node13 : MidTree 4 := .split 3 19 node1 node12

private def node14 : MidTree 4 := .endState node13

private def node15 : MidTree 4 := .endState node1

private def node16 : MidTree 4 := .ask 8 ![.empty, node9, node14, node15]

private def node17 : MidTree 4 := .endState node16

private def node18 : MidTree 4 := .ask 11 ![node17, .empty, .empty, node15]

private def node19 : MidTree 4 := .split 3 19 node1 node2

private def node20 : MidTree 4 := .endState node19

private def node21 : MidTree 4 := .midState node1

private def node22 : MidTree 4 := .askAt 1 4 ![.empty, .empty, node20, node21]

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 4 ![.empty, node20, .empty, node15]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node27 : MidTree 4 := .endState node26

private def node28 : MidTree 4 := .ask 8 ![.empty, node23, node25, node27]

private def node29 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node30 : MidTree 4 := .split 3 16 node29 node2

private def node31 : MidTree 4 := .split 3 16 node0 node2

private def node32 : MidTree 4 := .split 0 22 node30 node31

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .endState node2

private def node35 : MidTree 4 := .split 3 16 node21 node34

private def node36 : MidTree 4 := .split 0 22 node35 node35

private def node37 : MidTree 4 := .split 2 20 node33 node36

private def node38 : MidTree 4 := .split 3 23 node37 node34

private def node39 : MidTree 4 := .ask 4 ![.empty, node38, .empty, .empty]

private def node40 : MidTree 4 := .midState node39

private def node41 : MidTree 4 := .ask 4 ![.empty, node34, .empty, .empty]

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .split 2 17 node40 node42

private def node44 : MidTree 4 := .split 1 10 node43 node34

private def node45 : MidTree 4 := .split 2 23 node44 node42

private def node46 : MidTree 4 := .askAt 4 18 ![.empty, .empty, .empty, node45]

private def node47 : MidTree 4 := .split 2 17 node28 node46

private def node48 : MidTree 4 := .split 3 21 node1 node47

private def node49 : MidTree 4 := .endState node48

private def node50 : MidTree 4 := .endState node0

private def node51 : MidTree 4 := .split 3 17 node21 node34

private def node52 : MidTree 4 := .split 2 29 node15 node51

private def node53 : MidTree 4 := .split 0 11 node52 node52

private def node54 : MidTree 4 := .split 3 14 node21 node53

private def node55 : MidTree 4 := .split 2 26 node50 node54

private def node56 : MidTree 4 := .split 0 16 node52 node52

private def node57 : MidTree 4 := .split 3 14 node21 node56

private def node58 : MidTree 4 := .split 2 26 node50 node57

private def node59 : MidTree 4 := .split 0 13 node55 node58

private def node60 : MidTree 4 := .split 0 21 node52 node52

private def node61 : MidTree 4 := .split 0 23 node60 node52

private def node62 : MidTree 4 := .split 3 14 node21 node61

private def node63 : MidTree 4 := .split 2 26 node50 node62

private def node64 : MidTree 4 := .split 0 18 node59 node63

private def node65 : MidTree 4 := .split 3 9 node21 node64

private def node66 : MidTree 4 := .split 2 21 node50 node65

private def node67 : MidTree 4 := .split 3 19 node66 node34

private def node68 : MidTree 4 := .askAt 3 4 ![.empty, node67, .empty, node21]

private def node69 : MidTree 4 := .midState node68

private def node70 : MidTree 4 := .askAt 1 11 ![node49, .empty, node69, node15]

private def node71 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, node21]

private def node72 : MidTree 4 := .midState node41

private def node73 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node72]

private def node74 : MidTree 4 := .split 2 24 node71 node73

private def node75 : MidTree 4 := .split 3 22 node1 node2

private def node76 : MidTree 4 := .midState node75

private def node77 : MidTree 4 := .askAt 3 5 ![.empty, node76, .empty, node21]

private def node78 : MidTree 4 := .split 2 24 node77 node73

private def node79 : MidTree 4 := .split 1 3 node74 node78

private def node80 : MidTree 4 := .split 3 19 node0 node2

private def node81 : MidTree 4 := .split 2 22 node80 node19

private def node82 : MidTree 4 := .split 3 25 node81 node2

private def node83 : MidTree 4 := .midState node82

private def node84 : MidTree 4 := .askAt 3 5 ![.empty, node83, .empty, node21]

private def node85 : MidTree 4 := .split 2 24 node84 node73

private def node86 : MidTree 4 := .split 1 3 node74 node85

private def node87 : MidTree 4 := .split 3 24 node79 node86

private def node88 : MidTree 4 := .split 2 20 node70 node87

private def node89 : MidTree 4 := .split 1 8 node43 node34

private def node90 : MidTree 4 := .split 2 23 node89 node42

private def node91 : MidTree 4 := .askAt 4 18 ![.empty, .empty, .empty, node90]

private def node92 : MidTree 4 := .split 2 17 node28 node91

private def node93 : MidTree 4 := .ask 4 ![.empty, .empty, node20, node15]

private def node94 : MidTree 4 := .endState node93

private def node95 : MidTree 4 := .midState node2

private def node96 : MidTree 4 := .split 2 17 node94 node95

private def node97 : MidTree 4 := .split 2 17 node15 node95

private def node98 : MidTree 4 := .askAt 4 8 ![.empty, node96, node95, node97]

private def node99 : MidTree 4 := .split 1 10 node92 node98

private def node100 : MidTree 4 := .split 3 21 node1 node99

private def node101 : MidTree 4 := .endState node100

private def node102 : MidTree 4 := .askAt 1 11 ![node101, .empty, node69, node15]

private def node103 : MidTree 4 := .split 1 10 node78 node2

private def node104 : MidTree 4 := .split 1 10 node85 node2

private def node105 : MidTree 4 := .split 3 24 node103 node104

private def node106 : MidTree 4 := .split 2 20 node102 node105

private def node107 : MidTree 4 := .split 1 6 node88 node106

private def node108 : MidTree 4 := .split 3 26 node47 node47

private def node109 : MidTree 4 := .endState node108

private def node110 : MidTree 4 := .split 3 18 node21 node34

private def node111 : MidTree 4 := .split 2 26 node15 node110

private def node112 : MidTree 4 := .split 0 13 node111 node111

private def node113 : MidTree 4 := .split 3 14 node21 node112

private def node114 : MidTree 4 := .split 0 23 node110 node110

private def node115 : MidTree 4 := .split 2 26 node15 node114

private def node116 : MidTree 4 := .split 3 14 node21 node115

private def node117 : MidTree 4 := .split 0 18 node113 node116

private def node118 : MidTree 4 := .split 2 21 node15 node117

private def node119 : MidTree 4 := .split 3 22 node118 node34

private def node120 : MidTree 4 := .askAt 3 4 ![.empty, node119, .empty, node21]

private def node121 : MidTree 4 := .midState node120

private def node122 : MidTree 4 := .askAt 1 11 ![node109, .empty, node121, node15]

private def node123 : MidTree 4 := .askAt 3 5 ![.empty, node95, .empty, .empty]

private def node124 : MidTree 4 := .split 2 20 node122 node123

private def node125 : MidTree 4 := .split 3 20 node1 node2

private def node126 : MidTree 4 := .midState node125

private def node127 : MidTree 4 := .split 2 17 node50 node126

private def node128 : MidTree 4 := .split 2 18 node0 node2

private def node129 : MidTree 4 := .midState node128

private def node130 : MidTree 4 := .askAt 4 4 ![.empty, .empty, node4, node129]

private def node131 : MidTree 4 := .endState node130

private def node132 : MidTree 4 := .split 3 19 node127 node131

private def node133 : MidTree 4 := .split 3 20 node0 node2

private def node134 : MidTree 4 := .midState node133

private def node135 : MidTree 4 := .split 2 21 node80 node19

private def node136 : MidTree 4 := .midState node135

private def node137 : MidTree 4 := .split 2 17 node15 node136

private def node138 : MidTree 4 := .askAt 4 8 ![.empty, node132, node134, node137]

private def node139 : MidTree 4 := .split 1 10 node92 node138

private def node140 : MidTree 4 := .split 3 26 node139 node99

private def node141 : MidTree 4 := .endState node140

private def node142 : MidTree 4 := .askAt 1 11 ![node141, .empty, node121, node15]

private def node143 : MidTree 4 := .split 2 20 node142 node123

private def node144 : MidTree 4 := .split 1 6 node124 node143

private def node145 : MidTree 4 := .split 3 29 node107 node144

private def node146 : MidTree 4 := .split 2 13 node18 node145

private def node147 : MidTree 4 := .askAt 1 4 ![.empty, node20, .empty, node21]

private def node148 : MidTree 4 := .endState node147

private def node149 : MidTree 4 := .ask 8 ![.empty, node94, node148, node27]

private def node150 : MidTree 4 := .split 1 20 node33 node36

private def node151 : MidTree 4 := .split 3 23 node150 node34

private def node152 : MidTree 4 := .ask 4 ![.empty, .empty, node151, .empty]

private def node153 : MidTree 4 := .midState node152

private def node154 : MidTree 4 := .ask 4 ![.empty, .empty, node34, .empty]

private def node155 : MidTree 4 := .endState node154

private def node156 : MidTree 4 := .split 1 17 node153 node155

private def node157 : MidTree 4 := .split 2 8 node156 node34

private def node158 : MidTree 4 := .split 1 23 node157 node155

private def node159 : MidTree 4 := .askAt 4 18 ![.empty, .empty, .empty, node158]

private def node160 : MidTree 4 := .split 1 17 node149 node159

private def node161 : MidTree 4 := .split 1 17 node25 node95

private def node162 : MidTree 4 := .split 1 17 node15 node95

private def node163 : MidTree 4 := .askAt 4 8 ![.empty, node95, node161, node162]

private def node164 : MidTree 4 := .split 2 10 node160 node163

private def node165 : MidTree 4 := .split 3 21 node1 node164

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .split 1 29 node15 node51

private def node168 : MidTree 4 := .split 0 11 node167 node167

private def node169 : MidTree 4 := .split 3 14 node21 node168

private def node170 : MidTree 4 := .split 1 26 node50 node169

private def node171 : MidTree 4 := .split 0 16 node167 node167

private def node172 : MidTree 4 := .split 3 14 node21 node171

private def node173 : MidTree 4 := .split 1 26 node50 node172

private def node174 : MidTree 4 := .split 0 13 node170 node173

private def node175 : MidTree 4 := .split 0 21 node167 node167

private def node176 : MidTree 4 := .split 0 23 node175 node167

private def node177 : MidTree 4 := .split 3 14 node21 node176

private def node178 : MidTree 4 := .split 1 26 node50 node177

private def node179 : MidTree 4 := .split 0 18 node174 node178

private def node180 : MidTree 4 := .split 3 9 node21 node179

private def node181 : MidTree 4 := .split 1 21 node50 node180

private def node182 : MidTree 4 := .split 3 19 node181 node34

private def node183 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node182, node21]

private def node184 : MidTree 4 := .midState node183

private def node185 : MidTree 4 := .askAt 1 11 ![node166, node184, .empty, node15]

private def node186 : MidTree 4 := .askAt 3 5 ![.empty, .empty, node76, node21]

private def node187 : MidTree 4 := .midState node154

private def node188 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node187]

private def node189 : MidTree 4 := .split 1 24 node186 node188

private def node190 : MidTree 4 := .split 1 22 node80 node19

private def node191 : MidTree 4 := .split 3 25 node190 node2

private def node192 : MidTree 4 := .midState node191

private def node193 : MidTree 4 := .askAt 3 5 ![.empty, .empty, node192, node21]

private def node194 : MidTree 4 := .split 1 24 node193 node188

private def node195 : MidTree 4 := .split 3 24 node189 node194

private def node196 : MidTree 4 := .split 2 6 node195 node195

private def node197 : MidTree 4 := .split 1 20 node185 node196

private def node198 : MidTree 4 := .split 1 17 node50 node126

private def node199 : MidTree 4 := .split 1 18 node0 node2

private def node200 : MidTree 4 := .midState node199

private def node201 : MidTree 4 := .askAt 4 4 ![.empty, node4, .empty, node200]

private def node202 : MidTree 4 := .endState node201

private def node203 : MidTree 4 := .split 3 19 node198 node202

private def node204 : MidTree 4 := .split 1 21 node80 node19

private def node205 : MidTree 4 := .midState node204

private def node206 : MidTree 4 := .split 1 17 node15 node205

private def node207 : MidTree 4 := .askAt 4 8 ![.empty, node134, node203, node206]

private def node208 : MidTree 4 := .split 2 10 node160 node207

private def node209 : MidTree 4 := .split 3 26 node208 node164

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .split 1 26 node15 node110

private def node212 : MidTree 4 := .split 0 13 node211 node211

private def node213 : MidTree 4 := .split 3 14 node21 node212

private def node214 : MidTree 4 := .split 1 26 node15 node114

private def node215 : MidTree 4 := .split 3 14 node21 node214

private def node216 : MidTree 4 := .split 0 18 node213 node215

private def node217 : MidTree 4 := .split 1 21 node15 node216

private def node218 : MidTree 4 := .split 3 22 node217 node34

private def node219 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node218, node21]

private def node220 : MidTree 4 := .midState node219

private def node221 : MidTree 4 := .askAt 1 11 ![node210, node220, .empty, node15]

private def node222 : MidTree 4 := .askAt 3 5 ![.empty, .empty, node95, .empty]

private def node223 : MidTree 4 := .split 1 20 node221 node222

private def node224 : MidTree 4 := .split 3 29 node197 node223

private def node225 : MidTree 4 := .split 2 13 node224 node2

private def node226 : MidTree 4 := .split 1 13 node146 node225

private def node227 : MidTree 4 := .split 3 19 node0 node226

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .midState node93

private def node230 : MidTree 4 := .askAt 2 11 ![.empty, node229, .empty, node15]

private def node231 : MidTree 4 := .endState node230

private def node232 : MidTree 4 := .split 1 26 node50 node35

private def node233 : MidTree 4 := .split 0 16 node232 node232

private def node234 : MidTree 4 := .split 3 11 node21 node233

private def node235 : MidTree 4 := .split 1 20 node50 node234

private def node236 : MidTree 4 := .split 3 20 node235 node34

private def node237 : MidTree 4 := .ask 4 ![.empty, .empty, node236, node21]

private def node238 : MidTree 4 := .midState node237

private def node239 : MidTree 4 := .split 1 18 node231 node238

private def node240 : MidTree 4 := .split 0 16 node30 node30

private def node241 : MidTree 4 := .split 3 16 node1 node2

private def node242 : MidTree 4 := .split 0 16 node241 node241

private def node243 : MidTree 4 := .split 1 19 node240 node242

private def node244 : MidTree 4 := .split 3 23 node243 node2

private def node245 : MidTree 4 := .endState node244

private def node246 : MidTree 4 := .ask 4 ![.empty, .empty, node245, .empty]

private def node247 : MidTree 4 := .midState node246

private def node248 : MidTree 4 := .askAt 2 11 ![.empty, node247, .empty, node15]

private def node249 : MidTree 4 := .endState node248

private def node250 : MidTree 4 := .split 3 17 node26 node2

private def node251 : MidTree 4 := .split 0 16 node250 node250

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .split 0 16 node51 node51

private def node254 : MidTree 4 := .split 1 20 node252 node253

private def node255 : MidTree 4 := .split 3 24 node254 node34

private def node256 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node255, .empty]

private def node257 : MidTree 4 := .midState node256

private def node258 : MidTree 4 := .split 1 18 node249 node257

private def node259 : MidTree 4 := .split 3 30 node239 node258

private def node260 : MidTree 4 := .split 2 10 node259 node34

private def node261 : MidTree 4 := .split 3 21 node15 node260

private def node262 : MidTree 4 := .midState node80

private def node263 : MidTree 4 := .ask 11 ![.empty, .empty, node262, node15]

private def node264 : MidTree 4 := .endState node263

private def node265 : MidTree 4 := .split 1 19 node15 node95

private def node266 : MidTree 4 := .ask 11 ![.empty, node262, .empty, node265]

private def node267 : MidTree 4 := .endState node266

private def node268 : MidTree 4 := .ask 7 ![.empty, node264, node267, node21]

private def node269 : MidTree 4 := .split 2 14 node268 node2

private def node270 : MidTree 4 := .split 3 19 node1 node269

private def node271 : MidTree 4 := .endState node270

private def node272 : MidTree 4 := .ask 4 ![node271, .empty, node20, node15]

private def node273 : MidTree 4 := .endState node272

private def node274 : MidTree 4 := .askAt 3 8 ![node261, node273, node4, node27]

private def node275 : MidTree 4 := .split 2 13 node274 node2

private def node276 : MidTree 4 := .askAt 4 4 ![.empty, .empty, node4, node21]

private def node277 : MidTree 4 := .split 0 19 node275 node276

private def node278 : MidTree 4 := .split 3 19 node1 node277

private def node279 : MidTree 4 := .endState node278

private def node280 : MidTree 4 := .midState node24

private def node281 : MidTree 4 := .askAt 2 11 ![.empty, .empty, node280, node15]

private def node282 : MidTree 4 := .endState node281

private def node283 : MidTree 4 := .split 2 26 node50 node35

private def node284 : MidTree 4 := .split 0 16 node283 node283

private def node285 : MidTree 4 := .split 3 11 node21 node284

private def node286 : MidTree 4 := .split 2 20 node50 node285

private def node287 : MidTree 4 := .split 3 20 node286 node34

private def node288 : MidTree 4 := .ask 4 ![.empty, node287, .empty, node21]

private def node289 : MidTree 4 := .midState node288

private def node290 : MidTree 4 := .split 2 18 node282 node289

private def node291 : MidTree 4 := .split 2 19 node240 node242

private def node292 : MidTree 4 := .split 3 23 node291 node2

private def node293 : MidTree 4 := .endState node292

private def node294 : MidTree 4 := .ask 4 ![.empty, node293, .empty, .empty]

private def node295 : MidTree 4 := .midState node294

private def node296 : MidTree 4 := .askAt 2 11 ![.empty, .empty, node295, node15]

private def node297 : MidTree 4 := .endState node296

private def node298 : MidTree 4 := .split 2 20 node252 node253

private def node299 : MidTree 4 := .split 3 24 node298 node34

private def node300 : MidTree 4 := .askAt 3 4 ![.empty, node299, .empty, .empty]

private def node301 : MidTree 4 := .midState node300

private def node302 : MidTree 4 := .split 2 18 node297 node301

private def node303 : MidTree 4 := .split 3 30 node290 node302

private def node304 : MidTree 4 := .split 1 10 node303 node34

private def node305 : MidTree 4 := .split 3 21 node15 node304

private def node306 : MidTree 4 := .split 2 19 node15 node95

private def node307 : MidTree 4 := .ask 11 ![.empty, .empty, node262, node306]

private def node308 : MidTree 4 := .endState node307

private def node309 : MidTree 4 := .ask 11 ![.empty, node262, .empty, node15]

private def node310 : MidTree 4 := .endState node309

private def node311 : MidTree 4 := .ask 7 ![.empty, node308, node310, node21]

private def node312 : MidTree 4 := .split 1 14 node311 node2

private def node313 : MidTree 4 := .split 3 19 node1 node312

private def node314 : MidTree 4 := .endState node313

private def node315 : MidTree 4 := .ask 4 ![node314, node20, .empty, node15]

private def node316 : MidTree 4 := .endState node315

private def node317 : MidTree 4 := .askAt 3 8 ![node305, node4, node316, node27]

private def node318 : MidTree 4 := .split 1 13 node317 node2

private def node319 : MidTree 4 := .askAt 4 4 ![.empty, node4, .empty, node21]

private def node320 : MidTree 4 := .split 0 19 node318 node319

private def node321 : MidTree 4 := .split 3 19 node1 node320

private def node322 : MidTree 4 := .endState node321

private def node323 : MidTree 4 := .ask 9 ![node228, node279, node322, node15]

private def node324 : MidTree 4 := .ask 13 ![.empty, .empty, node21, .empty]

private def node325 : MidTree 4 := .ask 8 ![.empty, node94, node14, node15]

private def node326 : MidTree 4 := .endState node325

private def node327 : MidTree 4 := .ask 11 ![node326, .empty, .empty, node15]

private def node328 : MidTree 4 := .midState node327

private def node329 : MidTree 4 := .ask 15 ![.empty, .empty, node15, .empty]

private def node330 : MidTree 4 := .midState node329

private def node331 : MidTree 4 := .ask 0 ![.empty, .empty, node328, node330]

private def node332 : MidTree 4 := .endState node331

private def node333 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node15]

private def node334 : MidTree 4 := .split 1 10 node333 node2

private def node335 : MidTree 4 := .split 3 19 node0 node334

private def node336 : MidTree 4 := .midState node335

private def node337 : MidTree 4 := .askAt 3 14 ![.empty, .empty, node21, .empty]

private def node338 : MidTree 4 := .split 3 18 node1 node2

private def node339 : MidTree 4 := .endState node338

private def node340 : MidTree 4 := .ask 15 ![.empty, .empty, node339, node34]

private def node341 : MidTree 4 := .endState node340

private def node342 : MidTree 4 := .ask 11 ![.empty, node341, .empty, .empty]

private def node343 : MidTree 4 := .askAt 1 13 ![.empty, .empty, node21, node95]

private def node344 : MidTree 4 := .ask 15 ![.empty, .empty, node20, node34]

private def node345 : MidTree 4 := .endState node344

private def node346 : MidTree 4 := .ask 11 ![.empty, node345, .empty, node34]

private def node347 : MidTree 4 := .split 1 18 node343 node346

private def node348 : MidTree 4 := .split 3 5 node342 node347

private def node349 : MidTree 4 := .split 2 30 node1 node348

private def node350 : MidTree 4 := .ask 15 ![.empty, .empty, node20, node95]

private def node351 : MidTree 4 := .endState node350

private def node352 : MidTree 4 := .ask 15 ![.empty, node20, .empty, node34]

private def node353 : MidTree 4 := .endState node352

private def node354 : MidTree 4 := .ask 11 ![.empty, node351, node353, node34]

private def node355 : MidTree 4 := .split 1 23 node349 node354

private def node356 : MidTree 4 := .split 3 17 node1 node2

private def node357 : MidTree 4 := .split 3 15 node1 node2

private def node358 : MidTree 4 := .midState node357

private def node359 : MidTree 4 := .askAt 1 13 ![.empty, .empty, node358, node95]

private def node360 : MidTree 4 := .split 1 18 node359 node346

private def node361 : MidTree 4 := .split 3 17 node360 node2

private def node362 : MidTree 4 := .split 2 30 node356 node361

private def node363 : MidTree 4 := .split 1 23 node362 node354

private def node364 : MidTree 4 := .split 3 11 node355 node363

private def node365 : MidTree 4 := .endState node364

private def node366 : MidTree 4 := .split 3 22 node15 node95

private def node367 : MidTree 4 := .split 1 12 node366 node34

private def node368 : MidTree 4 := .split 0 8 node367 node367

private def node369 : MidTree 4 := .split 3 26 node368 node95

private def node370 : MidTree 4 := .split 1 17 node369 node34

private def node371 : MidTree 4 := .split 0 22 node367 node367

private def node372 : MidTree 4 := .split 3 26 node371 node95

private def node373 : MidTree 4 := .split 1 17 node372 node34

private def node374 : MidTree 4 := .split 0 15 node370 node373

private def node375 : MidTree 4 := .split 3 17 node15 node374

private def node376 : MidTree 4 := .ask 15 ![.empty, .empty, node375, node95]

private def node377 : MidTree 4 := .midState node376

private def node378 : MidTree 4 := .ask 8 ![node365, node377, .empty, node34]

private def node379 : MidTree 4 := .split 1 19 node337 node378

private def node380 : MidTree 4 := .split 2 30 node1 node379

private def node381 : MidTree 4 := .split 1 12 node324 node380

private def node382 : MidTree 4 := .split 2 21 node26 node381

private def node383 : MidTree 4 := .endState node382

private def node384 : MidTree 4 := .askAt 2 4 ![.empty, node332, node336, node383]

private def node385 : MidTree 4 := .endState node384

private def node386 : MidTree 4 := .askAt 1 12 ![.empty, .empty, node262, node95]

private def node387 : MidTree 4 := .endState node386

private def node388 : MidTree 4 := .split 1 13 node303 node34

private def node389 : MidTree 4 := .split 3 22 node15 node388

private def node390 : MidTree 4 := .split 0 19 node75 node75

private def node391 : MidTree 4 := .endState node390

private def node392 : MidTree 4 := .split 0 8 node75 node75

private def node393 : MidTree 4 := .split 3 14 node1 node392

private def node394 : MidTree 4 := .midState node393

private def node395 : MidTree 4 := .midState node19

private def node396 : MidTree 4 := .split 1 20 node395 node34

private def node397 : MidTree 4 := .askAt 4 10 ![.empty, node394, .empty, node396]

private def node398 : MidTree 4 := .endState node397

private def node399 : MidTree 4 := .askAt 3 14 ![.empty, node21, node398, .empty]

private def node400 : MidTree 4 := .ask 15 ![.empty, node15, .empty, .empty]

private def node401 : MidTree 4 := .midState node400

private def node402 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node401]

private def node403 : MidTree 4 := .endState node80

private def node404 : MidTree 4 := .ask 12 ![.empty, node403, .empty, node34]

private def node405 : MidTree 4 := .endState node404

private def node406 : MidTree 4 := .ask 8 ![.empty, .empty, node405, node34]

private def node407 : MidTree 4 := .split 2 16 node402 node406

private def node408 : MidTree 4 := .split 1 26 node0 node407

private def node409 : MidTree 4 := .split 3 9 node399 node408

private def node410 : MidTree 4 := .split 1 17 node0 node409

private def node411 : MidTree 4 := .split 1 21 node75 node75

private def node412 : MidTree 4 := .split 0 9 node411 node411

private def node413 : MidTree 4 := .midState node412

private def node414 : MidTree 4 := .split 1 16 node15 node413

private def node415 : MidTree 4 := .askAt 1 11 ![.empty, node262, .empty, node414]

private def node416 : MidTree 4 := .endState node415

private def node417 : MidTree 4 := .ask 7 ![.empty, node308, node416, node21]

private def node418 : MidTree 4 := .split 1 17 node417 node2

private def node419 : MidTree 4 := .split 3 19 node410 node418

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .askAt 4 4 ![node420, node20, .empty, node21]

private def node422 : MidTree 4 := .endState node421

private def node423 : MidTree 4 := .askAt 3 8 ![node389, node391, node422, node15]

private def node424 : MidTree 4 := .split 1 19 node423 node2

private def node425 : MidTree 4 := .endState node424

private def node426 : MidTree 4 := .askAt 2 9 ![node72, node34, node425, .empty]

private def node427 : MidTree 4 := .endState node426

private def node428 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node427]

private def node429 : MidTree 4 := .endState node428

private def node430 : MidTree 4 := .ask 15 ![.empty, .empty, node429, .empty]

private def node431 : MidTree 4 := .endState node430

private def node432 : MidTree 4 := .ask 7 ![node385, node387, node310, node431]

private def node433 : MidTree 4 := .split 3 22 node15 node304

private def node434 : MidTree 4 := .endState node75

private def node435 : MidTree 4 := .askAt 3 8 ![node433, node434, node316, node27]

private def node436 : MidTree 4 := .split 1 13 node435 node2

private def node437 : MidTree 4 := .split 1 15 node1 node2

private def node438 : MidTree 4 := .midState node437

private def node439 : MidTree 4 := .askAt 2 4 ![.empty, node434, .empty, node438]

private def node440 : MidTree 4 := .split 0 19 node436 node439

private def node441 : MidTree 4 := .endState node440

private def node442 : MidTree 4 := .askAt 2 9 ![node72, node34, node441, .empty]

private def node443 : MidTree 4 := .endState node442

private def node444 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node443]

private def node445 : MidTree 4 := .endState node444

private def node446 : MidTree 4 := .ask 15 ![.empty, .empty, node445, .empty]

private def node447 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node330]

private def node448 : MidTree 4 := .endState node447

private def node449 : MidTree 4 := .endState node337

private def node450 : MidTree 4 := .ask 4 ![.empty, node448, .empty, node449]

private def node451 : MidTree 4 := .endState node450

private def node452 : MidTree 4 := .split 1 12 node303 node34

private def node453 : MidTree 4 := .split 3 22 node15 node452

private def node454 : MidTree 4 := .split 1 16 node80 node80

private def node455 : MidTree 4 := .split 3 12 node0 node454

private def node456 : MidTree 4 := .askAt 4 10 ![.empty, node394, .empty, node34]

private def node457 : MidTree 4 := .split 1 23 node455 node456

private def node458 : MidTree 4 := .endState node457

private def node459 : MidTree 4 := .askAt 3 14 ![.empty, node21, node458, .empty]

private def node460 : MidTree 4 := .split 1 25 node0 node407

private def node461 : MidTree 4 := .split 3 9 node459 node460

private def node462 : MidTree 4 := .split 1 16 node0 node461

private def node463 : MidTree 4 := .split 1 20 node75 node75

private def node464 : MidTree 4 := .split 0 9 node463 node463

private def node465 : MidTree 4 := .midState node464

private def node466 : MidTree 4 := .split 1 15 node15 node465

private def node467 : MidTree 4 := .askAt 1 11 ![.empty, node262, .empty, node466]

private def node468 : MidTree 4 := .endState node467

private def node469 : MidTree 4 := .ask 7 ![.empty, node308, node468, node21]

private def node470 : MidTree 4 := .split 1 16 node469 node2

private def node471 : MidTree 4 := .split 3 19 node462 node470

private def node472 : MidTree 4 := .endState node471

private def node473 : MidTree 4 := .askAt 1 4 ![node472, node20, .empty, node21]

private def node474 : MidTree 4 := .endState node473

private def node475 : MidTree 4 := .askAt 3 8 ![node453, node434, node474, node27]

private def node476 : MidTree 4 := .split 1 17 node475 node2

private def node477 : MidTree 4 := .split 1 19 node1 node2

private def node478 : MidTree 4 := .midState node477

private def node479 : MidTree 4 := .askAt 2 4 ![.empty, node434, .empty, node478]

private def node480 : MidTree 4 := .split 0 19 node476 node479

private def node481 : MidTree 4 := .endState node480

private def node482 : MidTree 4 := .askAt 2 9 ![node72, node34, node481, .empty]

private def node483 : MidTree 4 := .endState node482

private def node484 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node483]

private def node485 : MidTree 4 := .endState node484

private def node486 : MidTree 4 := .ask 15 ![.empty, .empty, node485, .empty]

private def node487 : MidTree 4 := .endState node486

private def node488 : MidTree 4 := .ask 7 ![node451, .empty, .empty, node487]

private def node489 : MidTree 4 := .split 3 15 node0 node2

private def node490 : MidTree 4 := .endState node489

private def node491 : MidTree 4 := .split 2 20 node1 node2

private def node492 : MidTree 4 := .midState node491

private def node493 : MidTree 4 := .askAt 2 14 ![.empty, .empty, node490, node492]

private def node494 : MidTree 4 := .askAt 1 8 ![.empty, node94, node134, node50]

private def node495 : MidTree 4 := .split 0 22 node80 node19

private def node496 : MidTree 4 := .endState node495

private def node497 : MidTree 4 := .split 0 17 node35 node35

private def node498 : MidTree 4 := .split 1 26 node50 node497

private def node499 : MidTree 4 := .split 3 19 node498 node34

private def node500 : MidTree 4 := .split 0 27 node35 node35

private def node501 : MidTree 4 := .split 1 26 node15 node500

private def node502 : MidTree 4 := .split 3 19 node501 node34

private def node503 : MidTree 4 := .split 0 22 node499 node502

private def node504 : MidTree 4 := .split 1 20 node496 node503

private def node505 : MidTree 4 := .split 3 25 node504 node34

private def node506 : MidTree 4 := .ask 4 ![.empty, .empty, node505, .empty]

private def node507 : MidTree 4 := .split 1 24 node506 node222

private def node508 : MidTree 4 := .midState node507

private def node509 : MidTree 4 := .askAt 1 18 ![.empty, .empty, .empty, node508]

private def node510 : MidTree 4 := .split 1 20 node494 node509

private def node511 : MidTree 4 := .askAt 1 8 ![.empty, node94, node95, node50]

private def node512 : MidTree 4 := .split 1 20 node511 node509

private def node513 : MidTree 4 := .split 3 23 node510 node512

private def node514 : MidTree 4 := .split 2 9 node513 node2

private def node515 : MidTree 4 := .split 3 15 node0 node514

private def node516 : MidTree 4 := .endState node515

private def node517 : MidTree 4 := .split 3 20 node15 node95

private def node518 : MidTree 4 := .split 0 22 node517 node517

private def node519 : MidTree 4 := .split 0 22 node125 node125

private def node520 : MidTree 4 := .endState node519

private def node521 : MidTree 4 := .split 1 18 node518 node520

private def node522 : MidTree 4 := .split 3 13 node15 node521

private def node523 : MidTree 4 := .askAt 3 15 ![.empty, .empty, node522, .empty]

private def node524 : MidTree 4 := .midState node523

private def node525 : MidTree 4 := .split 0 22 node75 node75

private def node526 : MidTree 4 := .split 1 19 node525 node525

private def node527 : MidTree 4 := .split 3 14 node1 node526

private def node528 : MidTree 4 := .endState node527

private def node529 : MidTree 4 := .ask 15 ![.empty, .empty, node528, .empty]

private def node530 : MidTree 4 := .midState node529

private def node531 : MidTree 4 := .askAt 2 8 ![.empty, node530, .empty, node34]

private def node532 : MidTree 4 := .endState node531

private def node533 : MidTree 4 := .split 1 20 node524 node532

private def node534 : MidTree 4 := .split 1 18 node372 node34

private def node535 : MidTree 4 := .split 3 17 node15 node534

private def node536 : MidTree 4 := .ask 15 ![.empty, .empty, node535, node95]

private def node537 : MidTree 4 := .midState node536

private def node538 : MidTree 4 := .midState node340

private def node539 : MidTree 4 := .askAt 2 8 ![.empty, node538, .empty, node34]

private def node540 : MidTree 4 := .endState node539

private def node541 : MidTree 4 := .split 1 20 node537 node540

private def node542 : MidTree 4 := .split 3 7 node533 node541

private def node543 : MidTree 4 := .split 2 29 node15 node542

private def node544 : MidTree 4 := .split 3 15 node543 node34

private def node545 : MidTree 4 := .split 2 19 node516 node544

private def node546 : MidTree 4 := .split 2 19 node21 node34

private def node547 : MidTree 4 := .ask 8 ![.empty, .empty, node395, node546]

private def node548 : MidTree 4 := .endState node547

private def node549 : MidTree 4 := .split 1 19 node21 node34

private def node550 : MidTree 4 := .ask 8 ![.empty, node395, .empty, node549]

private def node551 : MidTree 4 := .endState node550

private def node552 : MidTree 4 := .askAt 1 12 ![.empty, node548, node551, node95]

private def node553 : MidTree 4 := .endState node552

private def node554 : MidTree 4 := .ask 15 ![node553, .empty, node20, node34]

private def node555 : MidTree 4 := .split 2 19 node93 node554

private def node556 : MidTree 4 := .endState node555

private def node557 : MidTree 4 := .endState node357

private def node558 : MidTree 4 := .split 2 19 node1 node2

private def node559 : MidTree 4 := .endState node558

private def node560 : MidTree 4 := .askAt 3 11 ![node545, node556, node557, node559]

private def node561 : MidTree 4 := .split 0 19 node493 node560

private def node562 : MidTree 4 := .endState node561

private def node563 : MidTree 4 := .askAt 2 10 ![node330, node562, node15, .empty]

private def node564 : MidTree 4 := .endState node563

private def node565 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node564]

private def node566 : MidTree 4 := .endState node565

private def node567 : MidTree 4 := .split 1 11 node303 node34

private def node568 : MidTree 4 := .split 3 22 node15 node567

private def node569 : MidTree 4 := .split 1 23 node0 node407

private def node570 : MidTree 4 := .split 3 9 node459 node569

private def node571 : MidTree 4 := .split 1 15 node0 node570

private def node572 : MidTree 4 := .split 1 15 node469 node2

private def node573 : MidTree 4 := .split 3 19 node571 node572

private def node574 : MidTree 4 := .endState node573

private def node575 : MidTree 4 := .ask 4 ![node574, node20, .empty, node21]

private def node576 : MidTree 4 := .endState node575

private def node577 : MidTree 4 := .askAt 3 8 ![node568, node434, node576, node27]

private def node578 : MidTree 4 := .split 1 16 node577 node2

private def node579 : MidTree 4 := .split 1 18 node1 node2

private def node580 : MidTree 4 := .midState node579

private def node581 : MidTree 4 := .askAt 2 4 ![.empty, node434, .empty, node580]

private def node582 : MidTree 4 := .split 0 19 node578 node581

private def node583 : MidTree 4 := .endState node582

private def node584 : MidTree 4 := .askAt 2 9 ![node72, node34, node583, .empty]

private def node585 : MidTree 4 := .endState node584

private def node586 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node585]

private def node587 : MidTree 4 := .endState node586

private def node588 : MidTree 4 := .ask 15 ![.empty, .empty, node587, .empty]

private def node589 : MidTree 4 := .midState node588

private def node590 : MidTree 4 := .ask 4 ![.empty, node566, .empty, node589]

private def node591 : MidTree 4 := .split 0 15 node488 node590

private def node592 : MidTree 4 := .split 3 14 node446 node591

private def node593 : MidTree 4 := .ask 11 ![.empty, node341, node21, .empty]

private def node594 : MidTree 4 := .split 1 21 node250 node356

private def node595 : MidTree 4 := .split 3 11 node1 node594

private def node596 : MidTree 4 := .midState node595

private def node597 : MidTree 4 := .ask 11 ![.empty, node345, node596, node34]

private def node598 : MidTree 4 := .split 1 18 node343 node597

private def node599 : MidTree 4 := .split 3 5 node593 node598

private def node600 : MidTree 4 := .split 2 28 node0 node599

private def node601 : MidTree 4 := .askAt 4 15 ![.empty, .empty, node20, node95]

private def node602 : MidTree 4 := .endState node601

private def node603 : MidTree 4 := .ask 11 ![.empty, node602, node353, node34]

private def node604 : MidTree 4 := .split 1 23 node600 node603

private def node605 : MidTree 4 := .split 3 17 node0 node2

private def node606 : MidTree 4 := .ask 11 ![.empty, node345, node358, node34]

private def node607 : MidTree 4 := .split 1 18 node359 node606

private def node608 : MidTree 4 := .split 3 17 node607 node2

private def node609 : MidTree 4 := .split 2 28 node605 node608

private def node610 : MidTree 4 := .split 1 23 node609 node603

private def node611 : MidTree 4 := .split 3 11 node604 node610

private def node612 : MidTree 4 := .endState node611

private def node613 : MidTree 4 := .ask 8 ![node612, node377, .empty, node34]

private def node614 : MidTree 4 := .split 1 19 node337 node613

private def node615 : MidTree 4 := .split 2 26 node26 node614

private def node616 : MidTree 4 := .split 1 12 node324 node615

private def node617 : MidTree 4 := .endState node616

private def node618 : MidTree 4 := .ask 4 ![.empty, node448, .empty, node617]

private def node619 : MidTree 4 := .endState node618

private def node620 : MidTree 4 := .askAt 3 14 ![.empty, .empty, node395, node95]

private def node621 : MidTree 4 := .endState node620

private def node622 : MidTree 4 := .ask 7 ![node619, node621, .empty, node431]

private def node623 : MidTree 4 := .midState node430

private def node624 : MidTree 4 := .ask 4 ![.empty, node566, .empty, node623]

private def node625 : MidTree 4 := .split 0 15 node622 node624

private def node626 : MidTree 4 := .split 3 14 node588 node625

private def node627 : MidTree 4 := .split 1 4 node592 node626

private def node628 : MidTree 4 := .split 2 29 node1 node627

private def node629 : MidTree 4 := .split 0 10 node432 node628

private def node630 : MidTree 4 := .split 3 9 node324 node629

private def node631 : MidTree 4 := .endState node29

private def node632 : MidTree 4 := .ask 12 ![.empty, .empty, node631, .empty]

private def node633 : MidTree 4 := .endState node632

private def node634 : MidTree 4 := .endState node329

private def node635 : MidTree 4 := .split 0 9 node125 node125

private def node636 : MidTree 4 := .split 1 19 node635 node635

private def node637 : MidTree 4 := .split 3 13 node1 node636

private def node638 : MidTree 4 := .endState node637

private def node639 : MidTree 4 := .ask 15 ![.empty, .empty, node638, .empty]

private def node640 : MidTree 4 := .midState node639

private def node641 : MidTree 4 := .split 1 21 node634 node640

private def node642 : MidTree 4 := .split 2 32 node641 node641

private def node643 : MidTree 4 := .split 0 8 node642 node642

private def node644 : MidTree 4 := .split 1 15 node633 node643

private def node645 : MidTree 4 := .split 2 25 node50 node644

private def node646 : MidTree 4 := .askAt 4 0 ![.empty, .empty, .empty, node645]

private def node647 : MidTree 4 := .askAt 3 14 ![.empty, .empty, node358, node95]

private def node648 : MidTree 4 := .split 1 14 node447 node647

private def node649 : MidTree 4 := .split 2 29 node1 node648

private def node650 : MidTree 4 := .split 0 10 node646 node649

private def node651 : MidTree 4 := .split 3 9 node337 node650

private def node652 : MidTree 4 := .split 1 9 node630 node651

private def node653 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node34]

private def node654 : MidTree 4 := .split 2 24 node1 node653

private def node655 : MidTree 4 := .split 3 19 node654 node2

private def node656 : MidTree 4 := .midState node655

private def node657 : MidTree 4 := .endState node356

private def node658 : MidTree 4 := .ask 15 ![.empty, .empty, node657, node34]

private def node659 : MidTree 4 := .split 2 23 node0 node658

private def node660 : MidTree 4 := .split 3 19 node659 node2

private def node661 : MidTree 4 := .endState node660

private def node662 : MidTree 4 := .ask 11 ![.empty, node661, node353, node34]

private def node663 : MidTree 4 := .endState node662

private def node664 : MidTree 4 := .ask 8 ![node663, .empty, .empty, node34]

private def node665 : MidTree 4 := .midState node664

private def node666 : MidTree 4 := .ask 19 ![.empty, node665, .empty, node72]

private def node667 : MidTree 4 := .endState node666

private def node668 : MidTree 4 := .ask 8 ![.empty, node94, node25, node27]

private def node669 : MidTree 4 := .ask 8 ![.empty, node94, .empty, node50]

private def node670 : MidTree 4 := .askAt 1 6 ![.empty, .empty, node126, node21]

private def node671 : MidTree 4 := .split 1 19 node669 node670

private def node672 : MidTree 4 := .split 1 19 node133 node133

private def node673 : MidTree 4 := .split 2 7 node671 node672

private def node674 : MidTree 4 := .askAt 1 6 ![.empty, .empty, node95, node21]

private def node675 : MidTree 4 := .split 1 19 node669 node674

private def node676 : MidTree 4 := .split 2 7 node675 node2

private def node677 : MidTree 4 := .split 3 26 node673 node676

private def node678 : MidTree 4 := .split 1 12 node668 node677

private def node679 : MidTree 4 := .ask 8 ![.empty, node134, node25, node15]

private def node680 : MidTree 4 := .split 2 22 node679 node73

private def node681 : MidTree 4 := .split 2 18 node133 node133

private def node682 : MidTree 4 := .split 3 26 node681 node2

private def node683 : MidTree 4 := .midState node682

private def node684 : MidTree 4 := .ask 8 ![.empty, node683, node25, node15]

private def node685 : MidTree 4 := .split 2 22 node684 node73

private def node686 : MidTree 4 := .split 3 26 node680 node685

private def node687 : MidTree 4 := .split 1 19 node125 node125

private def node688 : MidTree 4 := .split 2 22 node672 node687

private def node689 : MidTree 4 := .split 3 26 node688 node2

private def node690 : MidTree 4 := .split 1 12 node686 node689

private def node691 : MidTree 4 := .split 2 14 node678 node690

private def node692 : MidTree 4 := .endState node691

private def node693 : MidTree 4 := .split 0 17 node250 node250

private def node694 : MidTree 4 := .split 0 17 node605 node605

private def node695 : MidTree 4 := .split 1 18 node693 node694

private def node696 : MidTree 4 := .split 1 18 node356 node356

private def node697 : MidTree 4 := .split 0 24 node695 node696

private def node698 : MidTree 4 := .split 3 24 node697 node2

private def node699 : MidTree 4 := .endState node698

private def node700 : MidTree 4 := .ask 4 ![.empty, .empty, node699, .empty]

private def node701 : MidTree 4 := .midState node700

private def node702 : MidTree 4 := .endState node693

private def node703 : MidTree 4 := .split 0 17 node51 node51

private def node704 : MidTree 4 := .split 2 20 node702 node703

private def node705 : MidTree 4 := .split 2 20 node657 node51

private def node706 : MidTree 4 := .split 0 24 node704 node705

private def node707 : MidTree 4 := .split 3 24 node706 node34

private def node708 : MidTree 4 := .askAt 3 4 ![.empty, node707, .empty, .empty]

private def node709 : MidTree 4 := .midState node708

private def node710 : MidTree 4 := .askAt 4 11 ![node692, node701, node709, node15]

private def node711 : MidTree 4 := .split 2 21 node710 node123

private def node712 : MidTree 4 := .split 1 17 node711 node222

private def node713 : MidTree 4 := .endState node712

private def node714 : MidTree 4 := .askAt 4 15 ![.empty, node656, node667, node713]

private def node715 : MidTree 4 := .endState node714

private def node716 : MidTree 4 := .split 2 17 node133 node133

private def node717 : MidTree 4 := .split 3 13 node0 node716

private def node718 : MidTree 4 := .midState node717

private def node719 : MidTree 4 := .endState node241

private def node720 : MidTree 4 := .split 1 22 node1 node2

private def node721 : MidTree 4 := .midState node720

private def node722 : MidTree 4 := .askAt 4 15 ![.empty, node719, .empty, node721]

private def node723 : MidTree 4 := .split 3 17 node722 node2

private def node724 : MidTree 4 := .endState node723

private def node725 : MidTree 4 := .ask 11 ![.empty, node351, node724, node34]

private def node726 : MidTree 4 := .endState node725

private def node727 : MidTree 4 := .split 2 21 node718 node726

private def node728 : MidTree 4 := .split 2 17 node80 node80

private def node729 : MidTree 4 := .split 3 25 node728 node2

private def node730 : MidTree 4 := .midState node729

private def node731 : MidTree 4 := .split 2 21 node730 node34

private def node732 : MidTree 4 := .split 3 19 node727 node731

private def node733 : MidTree 4 := .split 2 17 node31 node31

private def node734 : MidTree 4 := .split 2 17 node241 node241

private def node735 : MidTree 4 := .split 0 24 node733 node734

private def node736 : MidTree 4 := .midState node735

private def node737 : MidTree 4 := .split 2 21 node736 node34

private def node738 : MidTree 4 := .askAt 1 8 ![node732, .empty, node395, node737]

private def node739 : MidTree 4 := .endState node738

private def node740 : MidTree 4 := .split 2 24 node50 node35

private def node741 : MidTree 4 := .split 0 16 node740 node740

private def node742 : MidTree 4 := .split 3 11 node21 node741

private def node743 : MidTree 4 := .split 0 30 node35 node35

private def node744 : MidTree 4 := .split 2 24 node15 node743

private def node745 : MidTree 4 := .split 3 11 node21 node744

private def node746 : MidTree 4 := .split 0 23 node742 node745

private def node747 : MidTree 4 := .split 3 20 node746 node34

private def node748 : MidTree 4 := .ask 4 ![.empty, node747, .empty, node21]

private def node749 : MidTree 4 := .split 1 13 node748 node2

private def node750 : MidTree 4 := .split 3 17 node1 node749

private def node751 : MidTree 4 := .endState node750

private def node752 : MidTree 4 := .split 2 25 node50 node542

private def node753 : MidTree 4 := .split 3 15 node752 node34

private def node754 : MidTree 4 := .split 2 18 node31 node31

private def node755 : MidTree 4 := .split 2 18 node241 node241

private def node756 : MidTree 4 := .split 0 29 node754 node755

private def node757 : MidTree 4 := .midState node756

private def node758 : MidTree 4 := .split 2 22 node757 node34

private def node759 : MidTree 4 := .askAt 1 8 ![.empty, .empty, node395, node758]

private def node760 : MidTree 4 := .endState node759

private def node761 : MidTree 4 := .ask 12 ![.empty, node760, node551, node95]

private def node762 : MidTree 4 := .split 2 21 node1 node761

private def node763 : MidTree 4 := .ask 11 ![.empty, node94, .empty, node15]

private def node764 : MidTree 4 := .split 1 22 node763 node188

private def node765 : MidTree 4 := .split 2 13 node764 node2

private def node766 : MidTree 4 := .split 0 30 node605 node356

private def node767 : MidTree 4 := .split 3 24 node766 node2

private def node768 : MidTree 4 := .midState node767

private def node769 : MidTree 4 := .askAt 4 9 ![.empty, .empty, node768, node15]

private def node770 : MidTree 4 := .split 2 22 node125 node125

private def node771 : MidTree 4 := .split 3 26 node770 node2

private def node772 : MidTree 4 := .split 2 14 node769 node771

private def node773 : MidTree 4 := .endState node772

private def node774 : MidTree 4 := .askAt 3 5 ![.empty, node773, node95, .empty]

private def node775 : MidTree 4 := .split 3 29 node765 node774

private def node776 : MidTree 4 := .split 2 21 node775 node2

private def node777 : MidTree 4 := .split 3 19 node762 node776

private def node778 : MidTree 4 := .endState node777

private def node779 : MidTree 4 := .askAt 1 15 ![node778, .empty, node20, node95]

private def node780 : MidTree 4 := .endState node779

private def node781 : MidTree 4 := .split 0 19 node489 node357

private def node782 : MidTree 4 := .endState node781

private def node783 : MidTree 4 := .askAt 3 11 ![node753, node780, node782, node34]

private def node784 : MidTree 4 := .split 2 19 node1 node783

private def node785 : MidTree 4 := .endState node784

private def node786 : MidTree 4 := .askAt 2 10 ![node330, node785, node15, .empty]

private def node787 : MidTree 4 := .endState node786

private def node788 : MidTree 4 := .ask 0 ![.empty, .empty, node328, node787]

private def node789 : MidTree 4 := .endState node788

private def node790 : MidTree 4 := .askAt 4 4 ![.empty, .empty, node20, node21]

private def node791 : MidTree 4 := .endState node790

private def node792 : MidTree 4 := .ask 4 ![.empty, node20, .empty, node21]

private def node793 : MidTree 4 := .endState node792

private def node794 : MidTree 4 := .ask 8 ![.empty, node791, node793, node50]

private def node795 : MidTree 4 := .endState node794

private def node796 : MidTree 4 := .ask 11 ![node795, .empty, .empty, node15]

private def node797 : MidTree 4 := .split 1 7 node796 node2

private def node798 : MidTree 4 := .ask 8 ![.empty, node94, node793, node15]

private def node799 : MidTree 4 := .split 0 24 node797 node798

private def node800 : MidTree 4 := .split 1 15 node799 node2

private def node801 : MidTree 4 := .midState node800

private def node802 : MidTree 4 := .askAt 1 4 ![.empty, node789, node801, .empty]

private def node803 : MidTree 4 := .endState node802

private def node804 : MidTree 4 := .ask 12 ![node715, node739, node751, node803]

private def node805 : MidTree 4 := .split 0 19 node652 node804

private def node806 : MidTree 4 := .askAt 4 7 ![node385, node95, node310, node431]

private def node807 : MidTree 4 := .ask 8 ![.empty, node23, node793, node27]

private def node808 : MidTree 4 := .endState node807

private def node809 : MidTree 4 := .ask 11 ![node808, .empty, .empty, node15]

private def node810 : MidTree 4 := .split 2 10 node809 node2

private def node811 : MidTree 4 := .ask 8 ![.empty, node94, node793, node27]

private def node812 : MidTree 4 := .ask 8 ![.empty, .empty, node25, node50]

private def node813 : MidTree 4 := .split 2 26 node50 node497

private def node814 : MidTree 4 := .split 3 19 node813 node34

private def node815 : MidTree 4 := .split 2 26 node15 node500

private def node816 : MidTree 4 := .split 3 19 node815 node34

private def node817 : MidTree 4 := .split 0 22 node814 node816

private def node818 : MidTree 4 := .split 2 20 node496 node817

private def node819 : MidTree 4 := .split 3 25 node818 node34

private def node820 : MidTree 4 := .ask 4 ![.empty, node819, .empty, .empty]

private def node821 : MidTree 4 := .split 2 24 node820 node123

private def node822 : MidTree 4 := .midState node821

private def node823 : MidTree 4 := .askAt 1 18 ![.empty, .empty, .empty, node822]

private def node824 : MidTree 4 := .split 2 20 node812 node823

private def node825 : MidTree 4 := .split 1 8 node824 node2

private def node826 : MidTree 4 := .split 2 20 node812 node123

private def node827 : MidTree 4 := .split 1 8 node826 node2

private def node828 : MidTree 4 := .split 3 29 node825 node827

private def node829 : MidTree 4 := .split 2 13 node811 node828

private def node830 : MidTree 4 := .split 3 19 node0 node829

private def node831 : MidTree 4 := .endState node830

private def node832 : MidTree 4 := .split 0 12 node52 node52

private def node833 : MidTree 4 := .split 3 14 node21 node832

private def node834 : MidTree 4 := .split 2 26 node50 node833

private def node835 : MidTree 4 := .split 0 20 node52 node52

private def node836 : MidTree 4 := .split 3 14 node21 node835

private def node837 : MidTree 4 := .split 2 26 node50 node836

private def node838 : MidTree 4 := .split 0 16 node834 node837

private def node839 : MidTree 4 := .split 3 9 node21 node838

private def node840 : MidTree 4 := .split 2 21 node50 node839

private def node841 : MidTree 4 := .split 0 27 node52 node52

private def node842 : MidTree 4 := .split 3 14 node21 node841

private def node843 : MidTree 4 := .split 2 26 node50 node842

private def node844 : MidTree 4 := .split 0 34 node52 node52

private def node845 : MidTree 4 := .split 3 14 node21 node844

private def node846 : MidTree 4 := .split 2 26 node15 node845

private def node847 : MidTree 4 := .split 0 30 node843 node846

private def node848 : MidTree 4 := .split 3 9 node21 node847

private def node849 : MidTree 4 := .split 2 21 node15 node848

private def node850 : MidTree 4 := .split 0 23 node840 node849

private def node851 : MidTree 4 := .split 3 19 node850 node34

private def node852 : MidTree 4 := .askAt 3 4 ![.empty, node851, .empty, node21]

private def node853 : MidTree 4 := .midState node852

private def node854 : MidTree 4 := .askAt 1 11 ![node831, .empty, node853, node15]

private def node855 : MidTree 4 := .split 0 18 node810 node854

private def node856 : MidTree 4 := .split 2 20 node80 node80

private def node857 : MidTree 4 := .split 1 8 node824 node856

private def node858 : MidTree 4 := .split 3 25 node857 node825

private def node859 : MidTree 4 := .split 2 13 node811 node858

private def node860 : MidTree 4 := .endState node859

private def node861 : MidTree 4 := .split 0 12 node51 node51

private def node862 : MidTree 4 := .split 2 26 node15 node861

private def node863 : MidTree 4 := .split 2 26 node15 node51

private def node864 : MidTree 4 := .split 0 16 node862 node863

private def node865 : MidTree 4 := .split 3 13 node21 node864

private def node866 : MidTree 4 := .split 2 21 node15 node865

private def node867 : MidTree 4 := .split 0 30 node863 node863

private def node868 : MidTree 4 := .split 3 13 node21 node867

private def node869 : MidTree 4 := .split 2 21 node15 node868

private def node870 : MidTree 4 := .split 0 23 node866 node869

private def node871 : MidTree 4 := .split 3 21 node870 node34

private def node872 : MidTree 4 := .askAt 3 4 ![.empty, node871, .empty, node21]

private def node873 : MidTree 4 := .midState node872

private def node874 : MidTree 4 := .askAt 1 11 ![node860, .empty, node873, node15]

private def node875 : MidTree 4 := .split 0 18 node810 node874

private def node876 : MidTree 4 := .split 3 27 node855 node875

private def node877 : MidTree 4 := .split 2 19 node876 node2

private def node878 : MidTree 4 := .endState node877

private def node879 : MidTree 4 := .ask 4 ![.empty, .empty, node20, node21]

private def node880 : MidTree 4 := .endState node879

private def node881 : MidTree 4 := .ask 8 ![.empty, node880, node14, node15]

private def node882 : MidTree 4 := .endState node881

private def node883 : MidTree 4 := .ask 11 ![node882, .empty, .empty, node15]

private def node884 : MidTree 4 := .split 1 14 node883 node2

private def node885 : MidTree 4 := .endState node884

private def node886 : MidTree 4 := .ask 4 ![.empty, node878, node885, .empty]

private def node887 : MidTree 4 := .midState node886

private def node888 : MidTree 4 := .split 1 8 node303 node34

private def node889 : MidTree 4 := .split 3 22 node15 node888

private def node890 : MidTree 4 := .ask 13 ![.empty, node21, .empty, .empty]

private def node891 : MidTree 4 := .split 2 9 node517 node34

private def node892 : MidTree 4 := .split 0 11 node891 node891

private def node893 : MidTree 4 := .split 3 17 node15 node892

private def node894 : MidTree 4 := .split 2 12 node893 node657

private def node895 : MidTree 4 := .split 0 21 node891 node891

private def node896 : MidTree 4 := .split 3 17 node15 node895

private def node897 : MidTree 4 := .split 2 12 node896 node657

private def node898 : MidTree 4 := .split 0 16 node894 node897

private def node899 : MidTree 4 := .split 0 16 node356 node356

private def node900 : MidTree 4 := .endState node899

private def node901 : MidTree 4 := .split 2 18 node898 node900

private def node902 : MidTree 4 := .split 3 11 node15 node901

private def node903 : MidTree 4 := .askAt 3 15 ![.empty, node902, .empty, .empty]

private def node904 : MidTree 4 := .split 2 14 node890 node903

private def node905 : MidTree 4 := .split 1 30 node1 node904

private def node906 : MidTree 4 := .midState node905

private def node907 : MidTree 4 := .askAt 1 0 ![.empty, .empty, .empty, node906]

private def node908 : MidTree 4 := .askAt 1 11 ![.empty, node21, node353, node34]

private def node909 : MidTree 4 := .split 2 18 node907 node908

private def node910 : MidTree 4 := .midState node338

private def node911 : MidTree 4 := .askAt 1 11 ![.empty, node910, node353, node34]

private def node912 : MidTree 4 := .split 2 18 node907 node911

private def node913 : MidTree 4 := .split 3 14 node909 node912

private def node914 : MidTree 4 := .split 1 25 node1 node913

private def node915 : MidTree 4 := .split 3 22 node914 node2

private def node916 : MidTree 4 := .endState node915

private def node917 : MidTree 4 := .split 1 16 node889 node916

private def node918 : MidTree 4 := .split 1 17 node15 node76

private def node919 : MidTree 4 := .askAt 4 11 ![.empty, node262, .empty, node918]

private def node920 : MidTree 4 := .endState node919

private def node921 : MidTree 4 := .ask 7 ![.empty, node308, node920, node21]

private def node922 : MidTree 4 := .split 1 21 node395 node34

private def node923 : MidTree 4 := .askAt 4 10 ![.empty, node394, .empty, node922]

private def node924 : MidTree 4 := .endState node923

private def node925 : MidTree 4 := .askAt 3 14 ![.empty, node21, node924, .empty]

private def node926 : MidTree 4 := .split 1 29 node1 node407

private def node927 : MidTree 4 := .split 3 9 node925 node926

private def node928 : MidTree 4 := .split 3 19 node927 node2

private def node929 : MidTree 4 := .split 1 19 node921 node928

private def node930 : MidTree 4 := .endState node929

private def node931 : MidTree 4 := .split 2 11 node366 node34

private def node932 : MidTree 4 := .split 0 8 node931 node931

private def node933 : MidTree 4 := .split 3 26 node932 node95

private def node934 : MidTree 4 := .split 2 16 node933 node34

private def node935 : MidTree 4 := .split 0 22 node931 node931

private def node936 : MidTree 4 := .split 3 26 node935 node95

private def node937 : MidTree 4 := .split 2 16 node936 node34

private def node938 : MidTree 4 := .split 0 15 node934 node937

private def node939 : MidTree 4 := .split 3 17 node15 node938

private def node940 : MidTree 4 := .ask 15 ![.empty, node939, .empty, node95]

private def node941 : MidTree 4 := .split 1 17 node0 node940

private def node942 : MidTree 4 := .midState node941

private def node943 : MidTree 4 := .askAt 4 4 ![node930, node403, .empty, node942]

private def node944 : MidTree 4 := .endState node943

private def node945 : MidTree 4 := .split 1 16 node26 node2

private def node946 : MidTree 4 := .endState node945

private def node947 : MidTree 4 := .askAt 3 8 ![node917, node434, node944, node946]

private def node948 : MidTree 4 := .askAt 1 4 ![.empty, node434, .empty, node21]

private def node949 : MidTree 4 := .split 0 16 node947 node948

private def node950 : MidTree 4 := .endState node949

private def node951 : MidTree 4 := .askAt 2 9 ![node887, node95, node950, .empty]

private def node952 : MidTree 4 := .endState node951

private def node953 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node952]

private def node954 : MidTree 4 := .ask 4 ![.empty, node566, .empty, .empty]

private def node955 : MidTree 4 := .split 0 15 node488 node954

private def node956 : MidTree 4 := .split 3 24 node591 node955

private def node957 : MidTree 4 := .askAt 4 7 ![node619, node95, .empty, node431]

private def node958 : MidTree 4 := .split 0 15 node957 node624

private def node959 : MidTree 4 := .askAt 1 7 ![node619, node95, .empty, node431]

private def node960 : MidTree 4 := .split 0 15 node959 node954

private def node961 : MidTree 4 := .split 3 24 node958 node960

private def node962 : MidTree 4 := .split 1 4 node956 node961

private def node963 : MidTree 4 := .ask 7 ![node619, node95, .empty, .empty]

private def node964 : MidTree 4 := .split 3 29 node962 node963

private def node965 : MidTree 4 := .split 2 29 node953 node964

private def node966 : MidTree 4 := .split 0 10 node806 node965

private def node967 : MidTree 4 := .split 1 9 node966 node2

private def node968 : MidTree 4 := .split 0 12 node110 node110

private def node969 : MidTree 4 := .split 2 24 node15 node968

private def node970 : MidTree 4 := .split 2 24 node15 node110

private def node971 : MidTree 4 := .split 0 16 node969 node970

private def node972 : MidTree 4 := .split 3 14 node21 node971

private def node973 : MidTree 4 := .split 0 30 node110 node110

private def node974 : MidTree 4 := .split 2 24 node15 node973

private def node975 : MidTree 4 := .split 3 14 node21 node974

private def node976 : MidTree 4 := .split 0 23 node972 node975

private def node977 : MidTree 4 := .split 3 22 node976 node34

private def node978 : MidTree 4 := .askAt 3 4 ![.empty, node977, .empty, node21]

private def node979 : MidTree 4 := .split 1 13 node978 node2

private def node980 : MidTree 4 := .split 3 21 node1 node979

private def node981 : MidTree 4 := .endState node980

private def node982 : MidTree 4 := .askAt 4 12 ![node715, node95, node981, node803]

private def node983 : MidTree 4 := .split 0 19 node967 node982

private def node984 : MidTree 4 := .split 3 19 node805 node983

private def node985 : MidTree 4 := .split 2 19 node323 node984

private def node986 : MidTree 4 := .split 2 10 node333 node2

private def node987 : MidTree 4 := .split 3 19 node0 node986

private def node988 : MidTree 4 := .midState node987

private def node989 : MidTree 4 := .ask 8 ![.empty, node9, node25, node15]

private def node990 : MidTree 4 := .endState node989

private def node991 : MidTree 4 := .ask 11 ![node990, .empty, .empty, node15]

private def node992 : MidTree 4 := .midState node991

private def node993 : MidTree 4 := .ask 0 ![.empty, node992, .empty, node401]

private def node994 : MidTree 4 := .endState node993

private def node995 : MidTree 4 := .askAt 3 14 ![.empty, node21, .empty, .empty]

private def node996 : MidTree 4 := .ask 15 ![.empty, node339, .empty, node34]

private def node997 : MidTree 4 := .endState node996

private def node998 : MidTree 4 := .ask 11 ![.empty, .empty, node997, .empty]

private def node999 : MidTree 4 := .askAt 1 13 ![.empty, node21, .empty, node95]

private def node1000 : MidTree 4 := .ask 11 ![.empty, .empty, node353, node34]

private def node1001 : MidTree 4 := .split 2 18 node999 node1000

private def node1002 : MidTree 4 := .split 3 5 node998 node1001

private def node1003 : MidTree 4 := .split 1 30 node1 node1002

private def node1004 : MidTree 4 := .ask 15 ![.empty, node20, .empty, node95]

private def node1005 : MidTree 4 := .endState node1004

private def node1006 : MidTree 4 := .ask 11 ![.empty, node345, node1005, node34]

private def node1007 : MidTree 4 := .split 2 23 node1003 node1006

private def node1008 : MidTree 4 := .askAt 1 13 ![.empty, node358, .empty, node95]

private def node1009 : MidTree 4 := .split 2 18 node1008 node1000

private def node1010 : MidTree 4 := .split 3 17 node1009 node2

private def node1011 : MidTree 4 := .split 1 30 node356 node1010

private def node1012 : MidTree 4 := .split 2 23 node1011 node1006

private def node1013 : MidTree 4 := .split 3 11 node1007 node1012

private def node1014 : MidTree 4 := .endState node1013

private def node1015 : MidTree 4 := .split 2 12 node366 node34

private def node1016 : MidTree 4 := .split 0 8 node1015 node1015

private def node1017 : MidTree 4 := .split 3 26 node1016 node95

private def node1018 : MidTree 4 := .split 2 17 node1017 node34

private def node1019 : MidTree 4 := .split 0 22 node1015 node1015

private def node1020 : MidTree 4 := .split 3 26 node1019 node95

private def node1021 : MidTree 4 := .split 2 17 node1020 node34

private def node1022 : MidTree 4 := .split 0 15 node1018 node1021

private def node1023 : MidTree 4 := .split 3 17 node15 node1022

private def node1024 : MidTree 4 := .ask 15 ![.empty, node1023, .empty, node95]

private def node1025 : MidTree 4 := .midState node1024

private def node1026 : MidTree 4 := .ask 8 ![node1014, .empty, node1025, node34]

private def node1027 : MidTree 4 := .split 2 19 node995 node1026

private def node1028 : MidTree 4 := .split 1 30 node1 node1027

private def node1029 : MidTree 4 := .split 2 12 node890 node1028

private def node1030 : MidTree 4 := .split 1 21 node26 node1029

private def node1031 : MidTree 4 := .endState node1030

private def node1032 : MidTree 4 := .askAt 2 4 ![.empty, node988, node994, node1031]

private def node1033 : MidTree 4 := .endState node1032

private def node1034 : MidTree 4 := .askAt 1 12 ![.empty, node262, .empty, node95]

private def node1035 : MidTree 4 := .endState node1034

private def node1036 : MidTree 4 := .split 2 13 node259 node34

private def node1037 : MidTree 4 := .split 3 22 node15 node1036

private def node1038 : MidTree 4 := .split 2 20 node395 node34

private def node1039 : MidTree 4 := .askAt 4 10 ![.empty, .empty, node394, node1038]

private def node1040 : MidTree 4 := .endState node1039

private def node1041 : MidTree 4 := .askAt 3 14 ![.empty, node1040, node21, .empty]

private def node1042 : MidTree 4 := .ask 12 ![.empty, .empty, node403, node34]

private def node1043 : MidTree 4 := .endState node1042

private def node1044 : MidTree 4 := .ask 8 ![.empty, node1043, .empty, node34]

private def node1045 : MidTree 4 := .split 1 16 node447 node1044

private def node1046 : MidTree 4 := .split 2 26 node0 node1045

private def node1047 : MidTree 4 := .split 3 9 node1041 node1046

private def node1048 : MidTree 4 := .split 2 17 node0 node1047

private def node1049 : MidTree 4 := .split 2 21 node75 node75

private def node1050 : MidTree 4 := .split 0 9 node1049 node1049

private def node1051 : MidTree 4 := .midState node1050

private def node1052 : MidTree 4 := .split 2 16 node15 node1051

private def node1053 : MidTree 4 := .askAt 1 11 ![.empty, .empty, node262, node1052]

private def node1054 : MidTree 4 := .endState node1053

private def node1055 : MidTree 4 := .ask 7 ![.empty, node1054, node267, node21]

private def node1056 : MidTree 4 := .split 2 17 node1055 node2

private def node1057 : MidTree 4 := .split 3 19 node1048 node1056

private def node1058 : MidTree 4 := .endState node1057

private def node1059 : MidTree 4 := .askAt 4 4 ![node1058, .empty, node20, node21]

private def node1060 : MidTree 4 := .endState node1059

private def node1061 : MidTree 4 := .askAt 3 8 ![node1037, node1060, node391, node15]

private def node1062 : MidTree 4 := .split 2 19 node1061 node2

private def node1063 : MidTree 4 := .endState node1062

private def node1064 : MidTree 4 := .askAt 2 9 ![node187, node1063, node34, .empty]

private def node1065 : MidTree 4 := .endState node1064

private def node1066 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node1065]

private def node1067 : MidTree 4 := .endState node1066

private def node1068 : MidTree 4 := .ask 15 ![.empty, node1067, .empty, .empty]

private def node1069 : MidTree 4 := .endState node1068

private def node1070 : MidTree 4 := .ask 7 ![node1033, node264, node1035, node1069]

private def node1071 : MidTree 4 := .split 3 22 node15 node260

private def node1072 : MidTree 4 := .askAt 3 8 ![node1071, node273, node434, node27]

private def node1073 : MidTree 4 := .split 2 13 node1072 node2

private def node1074 : MidTree 4 := .split 2 15 node1 node2

private def node1075 : MidTree 4 := .midState node1074

private def node1076 : MidTree 4 := .askAt 2 4 ![.empty, .empty, node434, node1075]

private def node1077 : MidTree 4 := .split 0 19 node1073 node1076

private def node1078 : MidTree 4 := .endState node1077

private def node1079 : MidTree 4 := .askAt 2 9 ![node187, node1078, node34, .empty]

private def node1080 : MidTree 4 := .endState node1079

private def node1081 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node1080]

private def node1082 : MidTree 4 := .endState node1081

private def node1083 : MidTree 4 := .ask 15 ![.empty, node1082, .empty, .empty]

private def node1084 : MidTree 4 := .endState node402

private def node1085 : MidTree 4 := .endState node995

private def node1086 : MidTree 4 := .ask 4 ![.empty, .empty, node1084, node1085]

private def node1087 : MidTree 4 := .endState node1086

private def node1088 : MidTree 4 := .split 2 12 node259 node34

private def node1089 : MidTree 4 := .split 3 22 node15 node1088

private def node1090 : MidTree 4 := .split 2 16 node80 node80

private def node1091 : MidTree 4 := .split 3 12 node0 node1090

private def node1092 : MidTree 4 := .askAt 4 10 ![.empty, .empty, node394, node34]

private def node1093 : MidTree 4 := .split 2 23 node1091 node1092

private def node1094 : MidTree 4 := .endState node1093

private def node1095 : MidTree 4 := .askAt 3 14 ![.empty, node1094, node21, .empty]

private def node1096 : MidTree 4 := .split 2 25 node0 node1045

private def node1097 : MidTree 4 := .split 3 9 node1095 node1096

private def node1098 : MidTree 4 := .split 2 16 node0 node1097

private def node1099 : MidTree 4 := .split 2 20 node75 node75

private def node1100 : MidTree 4 := .split 0 9 node1099 node1099

private def node1101 : MidTree 4 := .midState node1100

private def node1102 : MidTree 4 := .split 2 15 node15 node1101

private def node1103 : MidTree 4 := .askAt 1 11 ![.empty, .empty, node262, node1102]

private def node1104 : MidTree 4 := .endState node1103

private def node1105 : MidTree 4 := .ask 7 ![.empty, node1104, node267, node21]

private def node1106 : MidTree 4 := .split 2 16 node1105 node2

private def node1107 : MidTree 4 := .split 3 19 node1098 node1106

private def node1108 : MidTree 4 := .endState node1107

private def node1109 : MidTree 4 := .askAt 1 4 ![node1108, .empty, node20, node21]

private def node1110 : MidTree 4 := .endState node1109

private def node1111 : MidTree 4 := .askAt 3 8 ![node1089, node1110, node434, node27]

private def node1112 : MidTree 4 := .split 2 17 node1111 node2

private def node1113 : MidTree 4 := .midState node558

private def node1114 : MidTree 4 := .askAt 2 4 ![.empty, .empty, node434, node1113]

private def node1115 : MidTree 4 := .split 0 19 node1112 node1114

private def node1116 : MidTree 4 := .endState node1115

private def node1117 : MidTree 4 := .askAt 2 9 ![node187, node1116, node34, .empty]

private def node1118 : MidTree 4 := .endState node1117

private def node1119 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node1118]

private def node1120 : MidTree 4 := .endState node1119

private def node1121 : MidTree 4 := .ask 15 ![.empty, node1120, .empty, .empty]

private def node1122 : MidTree 4 := .endState node1121

private def node1123 : MidTree 4 := .ask 7 ![node1087, .empty, .empty, node1122]

private def node1124 : MidTree 4 := .split 1 20 node1 node2

private def node1125 : MidTree 4 := .midState node1124

private def node1126 : MidTree 4 := .askAt 2 14 ![.empty, node490, .empty, node1125]

private def node1127 : MidTree 4 := .askAt 1 8 ![.empty, node134, node25, node50]

private def node1128 : MidTree 4 := .split 2 20 node1127 node823

private def node1129 : MidTree 4 := .askAt 1 8 ![.empty, node95, node25, node50]

private def node1130 : MidTree 4 := .split 2 20 node1129 node823

private def node1131 : MidTree 4 := .split 3 23 node1128 node1130

private def node1132 : MidTree 4 := .split 1 9 node1131 node2

private def node1133 : MidTree 4 := .split 3 15 node0 node1132

private def node1134 : MidTree 4 := .endState node1133

private def node1135 : MidTree 4 := .split 2 18 node518 node520

private def node1136 : MidTree 4 := .split 3 13 node15 node1135

private def node1137 : MidTree 4 := .askAt 3 15 ![.empty, node1136, .empty, .empty]

private def node1138 : MidTree 4 := .midState node1137

private def node1139 : MidTree 4 := .split 2 19 node525 node525

private def node1140 : MidTree 4 := .split 3 14 node1 node1139

private def node1141 : MidTree 4 := .endState node1140

private def node1142 : MidTree 4 := .ask 15 ![.empty, node1141, .empty, .empty]

private def node1143 : MidTree 4 := .midState node1142

private def node1144 : MidTree 4 := .askAt 2 8 ![.empty, .empty, node1143, node34]

private def node1145 : MidTree 4 := .endState node1144

private def node1146 : MidTree 4 := .split 2 20 node1138 node1145

private def node1147 : MidTree 4 := .split 2 18 node1020 node34

private def node1148 : MidTree 4 := .split 3 17 node15 node1147

private def node1149 : MidTree 4 := .ask 15 ![.empty, node1148, .empty, node95]

private def node1150 : MidTree 4 := .midState node1149

private def node1151 : MidTree 4 := .midState node996

private def node1152 : MidTree 4 := .askAt 2 8 ![.empty, .empty, node1151, node34]

private def node1153 : MidTree 4 := .endState node1152

private def node1154 : MidTree 4 := .split 2 20 node1150 node1153

private def node1155 : MidTree 4 := .split 3 7 node1146 node1154

private def node1156 : MidTree 4 := .split 1 29 node15 node1155

private def node1157 : MidTree 4 := .split 3 15 node1156 node34

private def node1158 : MidTree 4 := .split 1 19 node1134 node1157

private def node1159 : MidTree 4 := .ask 15 ![node553, node20, .empty, node34]

private def node1160 : MidTree 4 := .split 1 19 node24 node1159

private def node1161 : MidTree 4 := .endState node1160

private def node1162 : MidTree 4 := .endState node477

private def node1163 : MidTree 4 := .askAt 3 11 ![node1158, node557, node1161, node1162]

private def node1164 : MidTree 4 := .split 0 19 node1126 node1163

private def node1165 : MidTree 4 := .endState node1164

private def node1166 : MidTree 4 := .askAt 2 10 ![node401, node15, node1165, .empty]

private def node1167 : MidTree 4 := .endState node1166

private def node1168 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node1167]

private def node1169 : MidTree 4 := .endState node1168

private def node1170 : MidTree 4 := .split 2 11 node259 node34

private def node1171 : MidTree 4 := .split 3 22 node15 node1170

private def node1172 : MidTree 4 := .split 2 23 node0 node1045

private def node1173 : MidTree 4 := .split 3 9 node1095 node1172

private def node1174 : MidTree 4 := .split 2 15 node0 node1173

private def node1175 : MidTree 4 := .split 2 15 node1105 node2

private def node1176 : MidTree 4 := .split 3 19 node1174 node1175

private def node1177 : MidTree 4 := .endState node1176

private def node1178 : MidTree 4 := .ask 4 ![node1177, .empty, node20, node21]

private def node1179 : MidTree 4 := .endState node1178

private def node1180 : MidTree 4 := .askAt 3 8 ![node1171, node1179, node434, node27]

private def node1181 : MidTree 4 := .split 2 16 node1180 node2

private def node1182 : MidTree 4 := .split 2 18 node1 node2

private def node1183 : MidTree 4 := .midState node1182

private def node1184 : MidTree 4 := .askAt 2 4 ![.empty, .empty, node434, node1183]

private def node1185 : MidTree 4 := .split 0 19 node1181 node1184

private def node1186 : MidTree 4 := .endState node1185

private def node1187 : MidTree 4 := .askAt 2 9 ![node187, node1186, node34, .empty]

private def node1188 : MidTree 4 := .endState node1187

private def node1189 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node1188]

private def node1190 : MidTree 4 := .endState node1189

private def node1191 : MidTree 4 := .ask 15 ![.empty, node1190, .empty, .empty]

private def node1192 : MidTree 4 := .midState node1191

private def node1193 : MidTree 4 := .ask 4 ![.empty, .empty, node1169, node1192]

private def node1194 : MidTree 4 := .split 0 15 node1123 node1193

private def node1195 : MidTree 4 := .split 3 14 node1083 node1194

private def node1196 : MidTree 4 := .ask 11 ![.empty, node21, node997, .empty]

private def node1197 : MidTree 4 := .split 2 21 node250 node356

private def node1198 : MidTree 4 := .split 3 11 node1 node1197

private def node1199 : MidTree 4 := .midState node1198

private def node1200 : MidTree 4 := .ask 11 ![.empty, node1199, node353, node34]

private def node1201 : MidTree 4 := .split 2 18 node999 node1200

private def node1202 : MidTree 4 := .split 3 5 node1196 node1201

private def node1203 : MidTree 4 := .split 1 28 node0 node1202

private def node1204 : MidTree 4 := .askAt 4 15 ![.empty, node20, .empty, node95]

private def node1205 : MidTree 4 := .endState node1204

private def node1206 : MidTree 4 := .ask 11 ![.empty, node345, node1205, node34]

private def node1207 : MidTree 4 := .split 2 23 node1203 node1206

private def node1208 : MidTree 4 := .ask 11 ![.empty, node358, node353, node34]

private def node1209 : MidTree 4 := .split 2 18 node1008 node1208

private def node1210 : MidTree 4 := .split 3 17 node1209 node2

private def node1211 : MidTree 4 := .split 1 28 node605 node1210

private def node1212 : MidTree 4 := .split 2 23 node1211 node1206

private def node1213 : MidTree 4 := .split 3 11 node1207 node1212

private def node1214 : MidTree 4 := .endState node1213

private def node1215 : MidTree 4 := .ask 8 ![node1214, .empty, node1025, node34]

private def node1216 : MidTree 4 := .split 2 19 node995 node1215

private def node1217 : MidTree 4 := .split 1 26 node26 node1216

private def node1218 : MidTree 4 := .split 2 12 node890 node1217

private def node1219 : MidTree 4 := .endState node1218

private def node1220 : MidTree 4 := .ask 4 ![.empty, .empty, node1084, node1219]

private def node1221 : MidTree 4 := .endState node1220

private def node1222 : MidTree 4 := .askAt 3 14 ![.empty, node395, .empty, node95]

private def node1223 : MidTree 4 := .endState node1222

private def node1224 : MidTree 4 := .ask 7 ![node1221, .empty, node1223, node1069]

private def node1225 : MidTree 4 := .midState node1068

private def node1226 : MidTree 4 := .ask 4 ![.empty, .empty, node1169, node1225]

private def node1227 : MidTree 4 := .split 0 15 node1224 node1226

private def node1228 : MidTree 4 := .split 3 14 node1191 node1227

private def node1229 : MidTree 4 := .split 2 4 node1195 node1228

private def node1230 : MidTree 4 := .split 1 29 node1 node1229

private def node1231 : MidTree 4 := .split 0 10 node1070 node1230

private def node1232 : MidTree 4 := .split 3 9 node890 node1231

private def node1233 : MidTree 4 := .ask 12 ![.empty, node631, .empty, .empty]

private def node1234 : MidTree 4 := .endState node1233

private def node1235 : MidTree 4 := .endState node400

private def node1236 : MidTree 4 := .split 2 19 node635 node635

private def node1237 : MidTree 4 := .split 3 13 node1 node1236

private def node1238 : MidTree 4 := .endState node1237

private def node1239 : MidTree 4 := .ask 15 ![.empty, node1238, .empty, .empty]

private def node1240 : MidTree 4 := .midState node1239

private def node1241 : MidTree 4 := .split 2 21 node1235 node1240

private def node1242 : MidTree 4 := .split 1 32 node1241 node1241

private def node1243 : MidTree 4 := .split 0 8 node1242 node1242

private def node1244 : MidTree 4 := .split 2 15 node1234 node1243

private def node1245 : MidTree 4 := .split 1 25 node50 node1244

private def node1246 : MidTree 4 := .askAt 4 0 ![.empty, .empty, .empty, node1245]

private def node1247 : MidTree 4 := .askAt 3 14 ![.empty, node358, .empty, node95]

private def node1248 : MidTree 4 := .split 2 14 node402 node1247

private def node1249 : MidTree 4 := .split 1 29 node1 node1248

private def node1250 : MidTree 4 := .split 0 10 node1246 node1249

private def node1251 : MidTree 4 := .split 3 9 node995 node1250

private def node1252 : MidTree 4 := .split 2 9 node1232 node1251

private def node1253 : MidTree 4 := .ask 15 ![.empty, node657, .empty, node34]

private def node1254 : MidTree 4 := .split 1 23 node0 node1253

private def node1255 : MidTree 4 := .split 3 19 node1254 node2

private def node1256 : MidTree 4 := .endState node1255

private def node1257 : MidTree 4 := .ask 11 ![.empty, node345, node1256, node34]

private def node1258 : MidTree 4 := .endState node1257

private def node1259 : MidTree 4 := .ask 8 ![node1258, .empty, .empty, node34]

private def node1260 : MidTree 4 := .midState node1259

private def node1261 : MidTree 4 := .ask 19 ![.empty, .empty, node1260, node187]

private def node1262 : MidTree 4 := .endState node1261

private def node1263 : MidTree 4 := .split 1 24 node1 node653

private def node1264 : MidTree 4 := .split 3 19 node1263 node2

private def node1265 : MidTree 4 := .midState node1264

private def node1266 : MidTree 4 := .askAt 1 6 ![.empty, node126, .empty, node21]

private def node1267 : MidTree 4 := .split 2 19 node812 node1266

private def node1268 : MidTree 4 := .split 2 19 node133 node133

private def node1269 : MidTree 4 := .split 1 7 node1267 node1268

private def node1270 : MidTree 4 := .askAt 1 6 ![.empty, node95, .empty, node21]

private def node1271 : MidTree 4 := .split 2 19 node812 node1270

private def node1272 : MidTree 4 := .split 1 7 node1271 node2

private def node1273 : MidTree 4 := .split 3 26 node1269 node1272

private def node1274 : MidTree 4 := .split 2 12 node668 node1273

private def node1275 : MidTree 4 := .ask 8 ![.empty, node94, node134, node15]

private def node1276 : MidTree 4 := .split 1 22 node1275 node188

private def node1277 : MidTree 4 := .split 1 18 node133 node133

private def node1278 : MidTree 4 := .split 3 26 node1277 node2

private def node1279 : MidTree 4 := .midState node1278

private def node1280 : MidTree 4 := .ask 8 ![.empty, node94, node1279, node15]

private def node1281 : MidTree 4 := .split 1 22 node1280 node188

private def node1282 : MidTree 4 := .split 3 26 node1276 node1281

private def node1283 : MidTree 4 := .split 2 19 node125 node125

private def node1284 : MidTree 4 := .split 1 22 node1268 node1283

private def node1285 : MidTree 4 := .split 3 26 node1284 node2

private def node1286 : MidTree 4 := .split 2 12 node1282 node1285

private def node1287 : MidTree 4 := .split 1 14 node1274 node1286

private def node1288 : MidTree 4 := .endState node1287

private def node1289 : MidTree 4 := .split 1 20 node702 node703

private def node1290 : MidTree 4 := .split 1 20 node657 node51

private def node1291 : MidTree 4 := .split 0 24 node1289 node1290

private def node1292 : MidTree 4 := .split 3 24 node1291 node34

private def node1293 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node1292, .empty]

private def node1294 : MidTree 4 := .midState node1293

private def node1295 : MidTree 4 := .split 2 18 node693 node694

private def node1296 : MidTree 4 := .split 2 18 node356 node356

private def node1297 : MidTree 4 := .split 0 24 node1295 node1296

private def node1298 : MidTree 4 := .split 3 24 node1297 node2

private def node1299 : MidTree 4 := .endState node1298

private def node1300 : MidTree 4 := .ask 4 ![.empty, node1299, .empty, .empty]

private def node1301 : MidTree 4 := .midState node1300

private def node1302 : MidTree 4 := .askAt 4 11 ![node1288, node1294, node1301, node15]

private def node1303 : MidTree 4 := .split 1 21 node1302 node222

private def node1304 : MidTree 4 := .split 2 17 node1303 node123

private def node1305 : MidTree 4 := .endState node1304

private def node1306 : MidTree 4 := .askAt 4 15 ![.empty, node1262, node1265, node1305]

private def node1307 : MidTree 4 := .endState node1306

private def node1308 : MidTree 4 := .split 1 24 node50 node35

private def node1309 : MidTree 4 := .split 0 16 node1308 node1308

private def node1310 : MidTree 4 := .split 3 11 node21 node1309

private def node1311 : MidTree 4 := .split 1 24 node15 node743

private def node1312 : MidTree 4 := .split 3 11 node21 node1311

private def node1313 : MidTree 4 := .split 0 23 node1310 node1312

private def node1314 : MidTree 4 := .split 3 20 node1313 node34

private def node1315 : MidTree 4 := .ask 4 ![.empty, .empty, node1314, node21]

private def node1316 : MidTree 4 := .split 2 13 node1315 node2

private def node1317 : MidTree 4 := .split 3 17 node1 node1316

private def node1318 : MidTree 4 := .endState node1317

private def node1319 : MidTree 4 := .split 1 17 node133 node133

private def node1320 : MidTree 4 := .split 3 13 node0 node1319

private def node1321 : MidTree 4 := .midState node1320

private def node1322 : MidTree 4 := .split 2 22 node1 node2

private def node1323 : MidTree 4 := .midState node1322

private def node1324 : MidTree 4 := .askAt 4 15 ![.empty, .empty, node719, node1323]

private def node1325 : MidTree 4 := .split 3 17 node1324 node2

private def node1326 : MidTree 4 := .endState node1325

private def node1327 : MidTree 4 := .ask 11 ![.empty, node1326, node1005, node34]

private def node1328 : MidTree 4 := .endState node1327

private def node1329 : MidTree 4 := .split 1 21 node1321 node1328

private def node1330 : MidTree 4 := .split 1 17 node80 node80

private def node1331 : MidTree 4 := .split 3 25 node1330 node2

private def node1332 : MidTree 4 := .midState node1331

private def node1333 : MidTree 4 := .split 1 21 node1332 node34

private def node1334 : MidTree 4 := .split 3 19 node1329 node1333

private def node1335 : MidTree 4 := .split 1 17 node31 node31

private def node1336 : MidTree 4 := .split 1 17 node241 node241

private def node1337 : MidTree 4 := .split 0 24 node1335 node1336

private def node1338 : MidTree 4 := .midState node1337

private def node1339 : MidTree 4 := .split 1 21 node1338 node34

private def node1340 : MidTree 4 := .askAt 1 8 ![node1334, node395, .empty, node1339]

private def node1341 : MidTree 4 := .endState node1340

private def node1342 : MidTree 4 := .askAt 4 4 ![.empty, node20, .empty, node21]

private def node1343 : MidTree 4 := .endState node1342

private def node1344 : MidTree 4 := .ask 8 ![.empty, node880, node1343, node50]

private def node1345 : MidTree 4 := .endState node1344

private def node1346 : MidTree 4 := .ask 11 ![node1345, .empty, .empty, node15]

private def node1347 : MidTree 4 := .split 2 7 node1346 node2

private def node1348 : MidTree 4 := .ask 8 ![.empty, node880, node25, node15]

private def node1349 : MidTree 4 := .split 0 24 node1347 node1348

private def node1350 : MidTree 4 := .split 2 15 node1349 node2

private def node1351 : MidTree 4 := .midState node1350

private def node1352 : MidTree 4 := .split 1 25 node50 node1155

private def node1353 : MidTree 4 := .split 3 15 node1352 node34

private def node1354 : MidTree 4 := .split 1 18 node31 node31

private def node1355 : MidTree 4 := .split 1 18 node241 node241

private def node1356 : MidTree 4 := .split 0 29 node1354 node1355

private def node1357 : MidTree 4 := .midState node1356

private def node1358 : MidTree 4 := .split 1 22 node1357 node34

private def node1359 : MidTree 4 := .askAt 1 8 ![.empty, node395, .empty, node1358]

private def node1360 : MidTree 4 := .endState node1359

private def node1361 : MidTree 4 := .ask 12 ![.empty, node548, node1360, node95]

private def node1362 : MidTree 4 := .split 1 21 node1 node1361

private def node1363 : MidTree 4 := .ask 11 ![.empty, .empty, node25, node15]

private def node1364 : MidTree 4 := .split 2 22 node1363 node73

private def node1365 : MidTree 4 := .split 1 13 node1364 node2

private def node1366 : MidTree 4 := .askAt 4 9 ![.empty, node768, .empty, node15]

private def node1367 : MidTree 4 := .split 1 22 node125 node125

private def node1368 : MidTree 4 := .split 3 26 node1367 node2

private def node1369 : MidTree 4 := .split 1 14 node1366 node1368

private def node1370 : MidTree 4 := .endState node1369

private def node1371 : MidTree 4 := .askAt 3 5 ![.empty, node95, node1370, .empty]

private def node1372 : MidTree 4 := .split 3 29 node1365 node1371

private def node1373 : MidTree 4 := .split 1 21 node1372 node2

private def node1374 : MidTree 4 := .split 3 19 node1362 node1373

private def node1375 : MidTree 4 := .endState node1374

private def node1376 : MidTree 4 := .askAt 1 15 ![node1375, node20, .empty, node95]

private def node1377 : MidTree 4 := .endState node1376

private def node1378 : MidTree 4 := .askAt 3 11 ![node1353, node782, node1377, node34]

private def node1379 : MidTree 4 := .split 1 19 node1 node1378

private def node1380 : MidTree 4 := .endState node1379

private def node1381 : MidTree 4 := .askAt 2 10 ![node401, node15, node1380, .empty]

private def node1382 : MidTree 4 := .endState node1381

private def node1383 : MidTree 4 := .ask 0 ![.empty, node992, .empty, node1382]

private def node1384 : MidTree 4 := .endState node1383

private def node1385 : MidTree 4 := .askAt 1 4 ![.empty, node1351, node1384, .empty]

private def node1386 : MidTree 4 := .endState node1385

private def node1387 : MidTree 4 := .ask 12 ![node1307, node1318, node1341, node1386]

private def node1388 : MidTree 4 := .split 0 19 node1252 node1387

private def node1389 : MidTree 4 := .askAt 4 7 ![node1033, node264, node95, node1069]

private def node1390 : MidTree 4 := .ask 8 ![.empty, node9, node793, node15]

private def node1391 : MidTree 4 := .endState node1390

private def node1392 : MidTree 4 := .ask 11 ![node1391, .empty, .empty, node15]

private def node1393 : MidTree 4 := .split 2 14 node1392 node2

private def node1394 : MidTree 4 := .endState node1393

private def node1395 : MidTree 4 := .ask 8 ![.empty, node880, node148, node27]

private def node1396 : MidTree 4 := .endState node1395

private def node1397 : MidTree 4 := .ask 11 ![node1396, .empty, .empty, node15]

private def node1398 : MidTree 4 := .split 1 10 node1397 node2

private def node1399 : MidTree 4 := .ask 8 ![.empty, node880, node25, node27]

private def node1400 : MidTree 4 := .split 1 20 node669 node509

private def node1401 : MidTree 4 := .split 2 8 node1400 node2

private def node1402 : MidTree 4 := .split 1 20 node669 node222

private def node1403 : MidTree 4 := .split 2 8 node1402 node2

private def node1404 : MidTree 4 := .split 3 29 node1401 node1403

private def node1405 : MidTree 4 := .split 1 13 node1399 node1404

private def node1406 : MidTree 4 := .split 3 19 node0 node1405

private def node1407 : MidTree 4 := .endState node1406

private def node1408 : MidTree 4 := .split 0 12 node167 node167

private def node1409 : MidTree 4 := .split 3 14 node21 node1408

private def node1410 : MidTree 4 := .split 1 26 node50 node1409

private def node1411 : MidTree 4 := .split 0 20 node167 node167

private def node1412 : MidTree 4 := .split 3 14 node21 node1411

private def node1413 : MidTree 4 := .split 1 26 node50 node1412

private def node1414 : MidTree 4 := .split 0 16 node1410 node1413

private def node1415 : MidTree 4 := .split 3 9 node21 node1414

private def node1416 : MidTree 4 := .split 1 21 node50 node1415

private def node1417 : MidTree 4 := .split 0 27 node167 node167

private def node1418 : MidTree 4 := .split 3 14 node21 node1417

private def node1419 : MidTree 4 := .split 1 26 node50 node1418

private def node1420 : MidTree 4 := .split 0 34 node167 node167

private def node1421 : MidTree 4 := .split 3 14 node21 node1420

private def node1422 : MidTree 4 := .split 1 26 node15 node1421

private def node1423 : MidTree 4 := .split 0 30 node1419 node1422

private def node1424 : MidTree 4 := .split 3 9 node21 node1423

private def node1425 : MidTree 4 := .split 1 21 node15 node1424

private def node1426 : MidTree 4 := .split 0 23 node1416 node1425

private def node1427 : MidTree 4 := .split 3 19 node1426 node34

private def node1428 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node1427, node21]

private def node1429 : MidTree 4 := .midState node1428

private def node1430 : MidTree 4 := .askAt 1 11 ![node1407, node1429, .empty, node15]

private def node1431 : MidTree 4 := .split 0 18 node1398 node1430

private def node1432 : MidTree 4 := .split 1 20 node80 node80

private def node1433 : MidTree 4 := .split 2 8 node1400 node1432

private def node1434 : MidTree 4 := .split 3 25 node1433 node1401

private def node1435 : MidTree 4 := .split 1 13 node1399 node1434

private def node1436 : MidTree 4 := .endState node1435

private def node1437 : MidTree 4 := .split 1 26 node15 node861

private def node1438 : MidTree 4 := .split 1 26 node15 node51

private def node1439 : MidTree 4 := .split 0 16 node1437 node1438

private def node1440 : MidTree 4 := .split 3 13 node21 node1439

private def node1441 : MidTree 4 := .split 1 21 node15 node1440

private def node1442 : MidTree 4 := .split 0 30 node1438 node1438

private def node1443 : MidTree 4 := .split 3 13 node21 node1442

private def node1444 : MidTree 4 := .split 1 21 node15 node1443

private def node1445 : MidTree 4 := .split 0 23 node1441 node1444

private def node1446 : MidTree 4 := .split 3 21 node1445 node34

private def node1447 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node1446, node21]

private def node1448 : MidTree 4 := .midState node1447

private def node1449 : MidTree 4 := .askAt 1 11 ![node1436, node1448, .empty, node15]

private def node1450 : MidTree 4 := .split 0 18 node1398 node1449

private def node1451 : MidTree 4 := .split 3 27 node1431 node1450

private def node1452 : MidTree 4 := .split 1 19 node1451 node2

private def node1453 : MidTree 4 := .endState node1452

private def node1454 : MidTree 4 := .ask 4 ![.empty, node1394, node1453, .empty]

private def node1455 : MidTree 4 := .midState node1454

private def node1456 : MidTree 4 := .split 2 8 node259 node34

private def node1457 : MidTree 4 := .split 3 22 node15 node1456

private def node1458 : MidTree 4 := .split 1 9 node517 node34

private def node1459 : MidTree 4 := .split 0 11 node1458 node1458

private def node1460 : MidTree 4 := .split 3 17 node15 node1459

private def node1461 : MidTree 4 := .split 1 12 node1460 node657

private def node1462 : MidTree 4 := .split 0 21 node1458 node1458

private def node1463 : MidTree 4 := .split 3 17 node15 node1462

private def node1464 : MidTree 4 := .split 1 12 node1463 node657

private def node1465 : MidTree 4 := .split 0 16 node1461 node1464

private def node1466 : MidTree 4 := .split 1 18 node1465 node900

private def node1467 : MidTree 4 := .split 3 11 node15 node1466

private def node1468 : MidTree 4 := .askAt 3 15 ![.empty, .empty, node1467, .empty]

private def node1469 : MidTree 4 := .split 1 14 node324 node1468

private def node1470 : MidTree 4 := .midState node1469

private def node1471 : MidTree 4 := .askAt 1 0 ![.empty, .empty, .empty, node1470]

private def node1472 : MidTree 4 := .askAt 1 11 ![.empty, node345, node21, node34]

private def node1473 : MidTree 4 := .split 1 18 node1471 node1472

private def node1474 : MidTree 4 := .askAt 1 11 ![.empty, node345, node910, node34]

private def node1475 : MidTree 4 := .split 1 18 node1471 node1474

private def node1476 : MidTree 4 := .split 3 14 node1473 node1475

private def node1477 : MidTree 4 := .split 2 25 node1 node1476

private def node1478 : MidTree 4 := .split 3 22 node1477 node2

private def node1479 : MidTree 4 := .endState node1478

private def node1480 : MidTree 4 := .split 2 16 node1457 node1479

private def node1481 : MidTree 4 := .split 2 17 node15 node76

private def node1482 : MidTree 4 := .askAt 4 11 ![.empty, .empty, node262, node1481]

private def node1483 : MidTree 4 := .endState node1482

private def node1484 : MidTree 4 := .ask 7 ![.empty, node1483, node267, node21]

private def node1485 : MidTree 4 := .split 2 21 node395 node34

private def node1486 : MidTree 4 := .askAt 4 10 ![.empty, .empty, node394, node1485]

private def node1487 : MidTree 4 := .endState node1486

private def node1488 : MidTree 4 := .askAt 3 14 ![.empty, node1487, node21, .empty]

private def node1489 : MidTree 4 := .split 2 29 node1 node1045

private def node1490 : MidTree 4 := .split 3 9 node1488 node1489

private def node1491 : MidTree 4 := .split 3 19 node1490 node2

private def node1492 : MidTree 4 := .split 2 19 node1484 node1491

private def node1493 : MidTree 4 := .endState node1492

private def node1494 : MidTree 4 := .split 1 11 node366 node34

private def node1495 : MidTree 4 := .split 0 8 node1494 node1494

private def node1496 : MidTree 4 := .split 3 26 node1495 node95

private def node1497 : MidTree 4 := .split 1 16 node1496 node34

private def node1498 : MidTree 4 := .split 0 22 node1494 node1494

private def node1499 : MidTree 4 := .split 3 26 node1498 node95

private def node1500 : MidTree 4 := .split 1 16 node1499 node34

private def node1501 : MidTree 4 := .split 0 15 node1497 node1500

private def node1502 : MidTree 4 := .split 3 17 node15 node1501

private def node1503 : MidTree 4 := .ask 15 ![.empty, .empty, node1502, node95]

private def node1504 : MidTree 4 := .split 2 17 node0 node1503

private def node1505 : MidTree 4 := .midState node1504

private def node1506 : MidTree 4 := .askAt 4 4 ![node1493, .empty, node403, node1505]

private def node1507 : MidTree 4 := .endState node1506

private def node1508 : MidTree 4 := .split 2 16 node26 node2

private def node1509 : MidTree 4 := .endState node1508

private def node1510 : MidTree 4 := .askAt 3 8 ![node1480, node1507, node434, node1509]

private def node1511 : MidTree 4 := .askAt 1 4 ![.empty, .empty, node434, node21]

private def node1512 : MidTree 4 := .split 0 16 node1510 node1511

private def node1513 : MidTree 4 := .endState node1512

private def node1514 : MidTree 4 := .askAt 2 9 ![node1455, node1513, node95, .empty]

private def node1515 : MidTree 4 := .endState node1514

private def node1516 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node1515]

private def node1517 : MidTree 4 := .ask 4 ![.empty, .empty, node1169, .empty]

private def node1518 : MidTree 4 := .split 0 15 node1123 node1517

private def node1519 : MidTree 4 := .split 3 24 node1194 node1518

private def node1520 : MidTree 4 := .askAt 4 7 ![node1221, .empty, node95, node1069]

private def node1521 : MidTree 4 := .split 0 15 node1520 node1226

private def node1522 : MidTree 4 := .askAt 1 7 ![node1221, .empty, node95, node1069]

private def node1523 : MidTree 4 := .split 0 15 node1522 node1517

private def node1524 : MidTree 4 := .split 3 24 node1521 node1523

private def node1525 : MidTree 4 := .split 2 4 node1519 node1524

private def node1526 : MidTree 4 := .ask 7 ![node1221, .empty, node95, .empty]

private def node1527 : MidTree 4 := .split 3 29 node1525 node1526

private def node1528 : MidTree 4 := .split 1 29 node1516 node1527

private def node1529 : MidTree 4 := .split 0 10 node1389 node1528

private def node1530 : MidTree 4 := .split 2 9 node1529 node2

private def node1531 : MidTree 4 := .split 1 24 node15 node968

private def node1532 : MidTree 4 := .split 1 24 node15 node110

private def node1533 : MidTree 4 := .split 0 16 node1531 node1532

private def node1534 : MidTree 4 := .split 3 14 node21 node1533

private def node1535 : MidTree 4 := .split 1 24 node15 node973

private def node1536 : MidTree 4 := .split 3 14 node21 node1535

private def node1537 : MidTree 4 := .split 0 23 node1534 node1536

private def node1538 : MidTree 4 := .split 3 22 node1537 node34

private def node1539 : MidTree 4 := .askAt 3 4 ![.empty, .empty, node1538, node21]

private def node1540 : MidTree 4 := .split 2 13 node1539 node2

private def node1541 : MidTree 4 := .split 3 21 node1 node1540

private def node1542 : MidTree 4 := .endState node1541

private def node1543 : MidTree 4 := .askAt 4 12 ![node1307, node1542, node95, node1386]

private def node1544 : MidTree 4 := .split 0 19 node1530 node1543

private def node1545 : MidTree 4 := .split 3 19 node1388 node1544

private def node1546 : MidTree 4 := .split 0 22 node366 node366

private def node1547 : MidTree 4 := .endState node525

private def node1548 : MidTree 4 := .split 1 18 node1546 node1547

private def node1549 : MidTree 4 := .split 3 14 node15 node1548

private def node1550 : MidTree 4 := .ask 15 ![.empty, .empty, node1549, .empty]

private def node1551 : MidTree 4 := .midState node1550

private def node1552 : MidTree 4 := .ask 15 ![.empty, .empty, node557, node34]

private def node1553 : MidTree 4 := .midState node1552

private def node1554 : MidTree 4 := .askAt 2 8 ![.empty, node1553, .empty, node34]

private def node1555 : MidTree 4 := .endState node1554

private def node1556 : MidTree 4 := .split 1 19 node1551 node1555

private def node1557 : MidTree 4 := .split 3 19 node15 node95

private def node1558 : MidTree 4 := .askAt 3 15 ![.empty, .empty, node1557, node95]

private def node1559 : MidTree 4 := .midState node1558

private def node1560 : MidTree 4 := .midState node344

private def node1561 : MidTree 4 := .askAt 2 8 ![.empty, node1560, .empty, node34]

private def node1562 : MidTree 4 := .endState node1561

private def node1563 : MidTree 4 := .split 1 19 node1559 node1562

private def node1564 : MidTree 4 := .split 3 9 node1556 node1563

private def node1565 : MidTree 4 := .split 2 25 node50 node1564

private def node1566 : MidTree 4 := .split 2 18 node1546 node1547

private def node1567 : MidTree 4 := .split 3 14 node15 node1566

private def node1568 : MidTree 4 := .ask 15 ![.empty, node1567, .empty, .empty]

private def node1569 : MidTree 4 := .midState node1568

private def node1570 : MidTree 4 := .ask 15 ![.empty, node557, .empty, node34]

private def node1571 : MidTree 4 := .midState node1570

private def node1572 : MidTree 4 := .askAt 2 8 ![.empty, .empty, node1571, node34]

private def node1573 : MidTree 4 := .endState node1572

private def node1574 : MidTree 4 := .split 2 19 node1569 node1573

private def node1575 : MidTree 4 := .split 1 32 node1574 node1574

private def node1576 : MidTree 4 := .askAt 3 15 ![.empty, node1557, .empty, node95]

private def node1577 : MidTree 4 := .midState node1576

private def node1578 : MidTree 4 := .midState node352

private def node1579 : MidTree 4 := .askAt 2 8 ![.empty, .empty, node1578, node34]

private def node1580 : MidTree 4 := .endState node1579

private def node1581 : MidTree 4 := .split 2 19 node1577 node1580

private def node1582 : MidTree 4 := .split 1 32 node1581 node1581

private def node1583 : MidTree 4 := .split 3 9 node1575 node1582

private def node1584 : MidTree 4 := .endState node653

private def node1585 : MidTree 4 := .split 2 25 node1583 node1584

private def node1586 : MidTree 4 := .split 1 25 node1565 node1585

private def node1587 : MidTree 4 := .split 3 19 node1586 node34

private def node1588 : MidTree 4 := .askAt 3 11 ![node1587, node780, node1377, node34]

private def node1589 : MidTree 4 := .split 2 19 node1545 node1588

private def node1590 : MidTree 4 := .split 1 19 node985 node1589

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 19 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 19)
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
private theorem piece0 : checked node0 8 none ![(18,18),(0,27),(0,27),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node18 8 none ![(18,18),(0,13),(0,13),(20,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node49 7 (some (1,![(15,21),(0,9),(11,23),(13,37)])) ![(22,22),(0,13),(7,27),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node69 7 (some (1,![(15,21),(0,9),(11,23),(13,37)])) ![(13,23),(0,13),(22,22),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node15 7 (some (1,![(15,21),(0,9),(11,23),(13,37)])) ![(13,23),(0,13),(7,27),(22,22)] := by decide

private theorem piece5 : checked node70 8 none ![(18,18),(0,6),(14,20),(20,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece2 (by decide) (by decide)
  · trivial
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece4 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece6 : checked node87 8 none ![(18,18),(0,6),(21,27),(20,29)] := by decide

private theorem piece7 : checked node88 8 none ![(18,18),(0,6),(14,27),(20,29)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece8 : checked node101 7 (some (1,![(15,21),(3,17),(11,23),(13,37)])) ![(22,22),(0,21),(7,27),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece9 : checked node69 7 (some (1,![(15,21),(3,17),(11,23),(13,37)])) ![(13,23),(0,21),(22,22),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece10 : checked node15 7 (some (1,![(15,21),(3,17),(11,23),(13,37)])) ![(13,23),(0,21),(7,27),(22,22)] := by decide

private theorem piece11 : checked node102 8 none ![(18,18),(7,13),(14,20),(20,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece8 (by decide) (by decide)
  · trivial
  · exact transfer piece9 (by decide) (by decide)
  · exact transfer piece10 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece12 : checked node105 8 none ![(18,18),(7,13),(21,27),(20,29)] := by decide

private theorem piece13 : checked node106 8 none ![(18,18),(7,13),(14,27),(20,29)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

private theorem piece14 : checked node107 8 none ![(18,18),(0,13),(14,27),(20,29)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece15 : checked node47 7 none ![(22,22),(0,13),(7,27),(15,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece16 : checked node47 7 none ![(22,22),(0,13),(7,27),(27,38)] := by decide

private theorem piece17 : checked node108 7 none ![(22,22),(0,13),(7,27),(15,38)] := splitPiece (transfer piece15 (by decide) (by decide)) (transfer piece16 (by decide) (by decide))

private theorem piece18 : checked node109 7 (some (1,![(15,21),(0,9),(11,23),(23,38)])) ![(22,22),(0,13),(7,27),(15,38)] := endPiece (transfer piece17 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece19 : checked node121 7 (some (1,![(15,21),(0,9),(11,23),(23,38)])) ![(13,23),(0,13),(22,22),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece20 : checked node15 7 (some (1,![(15,21),(0,9),(11,23),(23,38)])) ![(13,23),(0,13),(7,27),(22,22)] := by decide

private theorem piece21 : checked node122 8 none ![(18,18),(0,6),(14,20),(30,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece18 (by decide) (by decide)
  · trivial
  · exact transfer piece19 (by decide) (by decide)
  · exact transfer piece20 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece22 : checked node123 8 none ![(18,18),(0,6),(21,27),(30,38)] := by decide

private theorem piece23 : checked node124 8 none ![(18,18),(0,6),(14,27),(30,38)] := splitPiece (transfer piece21 (by decide) (by decide)) (transfer piece22 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece24 : checked node139 7 none ![(22,22),(0,21),(7,27),(15,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece25 : checked node99 7 none ![(22,22),(0,21),(7,27),(27,38)] := by decide

private theorem piece26 : checked node140 7 none ![(22,22),(0,21),(7,27),(15,38)] := splitPiece (transfer piece24 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

private theorem piece27 : checked node141 7 (some (1,![(15,21),(3,17),(11,23),(23,38)])) ![(22,22),(0,21),(7,27),(15,38)] := endPiece (transfer piece26 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece28 : checked node121 7 (some (1,![(15,21),(3,17),(11,23),(23,38)])) ![(13,23),(0,21),(22,22),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node15 7 (some (1,![(15,21),(3,17),(11,23),(23,38)])) ![(13,23),(0,21),(7,27),(22,22)] := by decide

private theorem piece30 : checked node142 8 none ![(18,18),(7,13),(14,20),(30,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece27 (by decide) (by decide)
  · trivial
  · exact transfer piece28 (by decide) (by decide)
  · exact transfer piece29 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece31 : checked node123 8 none ![(18,18),(7,13),(21,27),(30,38)] := by decide

private theorem piece32 : checked node143 8 none ![(18,18),(7,13),(14,27),(30,38)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

private theorem piece33 : checked node144 8 none ![(18,18),(0,13),(14,27),(30,38)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

private theorem piece34 : checked node145 8 none ![(18,18),(0,13),(14,27),(20,38)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node146 8 none ![(18,18),(0,13),(0,27),(20,38)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece36 : checked node166 7 (some (1,![(15,21),(11,23),(0,17),(13,37)])) ![(22,22),(7,27),(0,21),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node184 7 (some (1,![(15,21),(11,23),(0,17),(13,37)])) ![(13,23),(22,22),(0,21),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node15 7 (some (1,![(15,21),(11,23),(0,17),(13,37)])) ![(13,23),(7,27),(0,21),(22,22)] := by decide

private theorem piece39 : checked node185 8 none ![(18,18),(14,20),(0,13),(20,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece36 (by decide) (by decide)
  · exact transfer piece37 (by decide) (by decide)
  · trivial
  · exact transfer piece38 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece40 : checked node196 8 none ![(18,18),(21,27),(0,13),(20,29)] := by decide

private theorem piece41 : checked node197 8 none ![(18,18),(14,27),(0,13),(20,29)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node208 7 none ![(22,22),(7,27),(0,21),(15,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece43 : checked node164 7 none ![(22,22),(7,27),(0,21),(27,38)] := by decide

private theorem piece44 : checked node209 7 none ![(22,22),(7,27),(0,21),(15,38)] := splitPiece (transfer piece42 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node210 7 (some (1,![(15,21),(11,23),(0,17),(23,38)])) ![(22,22),(7,27),(0,21),(15,38)] := endPiece (transfer piece44 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece46 : checked node220 7 (some (1,![(15,21),(11,23),(0,17),(23,38)])) ![(13,23),(22,22),(0,21),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece47 : checked node15 7 (some (1,![(15,21),(11,23),(0,17),(23,38)])) ![(13,23),(7,27),(0,21),(22,22)] := by decide

private theorem piece48 : checked node221 8 none ![(18,18),(14,20),(0,13),(30,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece45 (by decide) (by decide)
  · exact transfer piece46 (by decide) (by decide)
  · trivial
  · exact transfer piece47 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece49 : checked node222 8 none ![(18,18),(21,27),(0,13),(30,38)] := by decide

private theorem piece50 : checked node223 8 none ![(18,18),(14,27),(0,13),(30,38)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

private theorem piece51 : checked node224 8 none ![(18,18),(14,27),(0,13),(20,38)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece50 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece52 : checked node2 8 none ![(18,18),(14,27),(14,27),(20,38)] := by decide

private theorem piece53 : checked node225 8 none ![(18,18),(14,27),(0,27),(20,38)] := splitPiece (transfer piece51 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

private theorem piece54 : checked node226 8 none ![(18,18),(0,27),(0,27),(20,38)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece53 (by decide) (by decide))

private theorem piece55 : checked node227 8 none ![(18,18),(0,27),(0,27),(0,38)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node228 8 (some (0,![(1,37),(0,25),(0,25),(0,38)])) ![(18,18),(0,27),(0,27),(0,38)] := endPiece (transfer piece55 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece57 : checked node1 8 none ![(1,37),(18,18),(0,27),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece58 : checked node261 7 (some (3,![(1,25),(13,23),(0,19),(9,38)])) ![(16,16),(11,25),(0,21),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece59 : checked node273 7 (some (3,![(1,25),(13,23),(0,19),(9,38)])) ![(1,25),(16,16),(0,21),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece60 : checked node4 7 (some (3,![(1,25),(13,23),(0,19),(9,38)])) ![(1,25),(11,25),(16,16),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece61 : checked node27 7 (some (3,![(1,25),(13,23),(0,19),(9,38)])) ![(1,25),(11,25),(0,21),(16,16)] := by decide

private theorem piece62 : checked node274 8 none ![(1,19),(18,18),(0,13),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece58 (by decide) (by decide)
  · exact transfer piece59 (by decide) (by decide)
  · exact transfer piece60 (by decide) (by decide)
  · exact transfer piece61 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece63 : checked node2 8 none ![(1,19),(18,18),(14,27),(20,38)] := by decide

private theorem piece64 : checked node275 8 none ![(1,19),(18,18),(0,27),(20,38)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece63 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece65 : checked node276 8 none ![(20,37),(18,18),(0,27),(20,38)] := by decide

private theorem piece66 : checked node277 8 none ![(1,37),(18,18),(0,27),(20,38)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node278 8 none ![(1,37),(18,18),(0,27),(0,38)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node279 8 (some (0,![(1,37),(0,25),(0,25),(0,38)])) ![(1,37),(18,18),(0,27),(0,38)] := endPiece (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node1 8 none ![(1,37),(0,27),(18,18),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node305 7 (some (3,![(1,25),(0,19),(13,23),(9,38)])) ![(16,16),(0,21),(11,25),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece71 : checked node4 7 (some (3,![(1,25),(0,19),(13,23),(9,38)])) ![(1,25),(16,16),(11,25),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece72 : checked node316 7 (some (3,![(1,25),(0,19),(13,23),(9,38)])) ![(1,25),(0,21),(16,16),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece73 : checked node27 7 (some (3,![(1,25),(0,19),(13,23),(9,38)])) ![(1,25),(0,21),(11,25),(16,16)] := by decide

private theorem piece74 : checked node317 8 none ![(1,19),(0,13),(18,18),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece70 (by decide) (by decide)
  · exact transfer piece71 (by decide) (by decide)
  · exact transfer piece72 (by decide) (by decide)
  · exact transfer piece73 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece75 : checked node2 8 none ![(1,19),(14,27),(18,18),(20,38)] := by decide

private theorem piece76 : checked node318 8 none ![(1,19),(0,27),(18,18),(20,38)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node319 8 none ![(20,37),(0,27),(18,18),(20,38)] := by decide

private theorem piece78 : checked node320 8 none ![(1,37),(0,27),(18,18),(20,38)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node321 8 none ![(1,37),(0,27),(18,18),(0,38)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

private theorem piece80 : checked node322 8 (some (0,![(1,37),(0,25),(0,25),(0,38)])) ![(1,37),(0,27),(18,18),(0,38)] := endPiece (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece81 : checked node15 8 (some (0,![(1,37),(0,25),(0,25),(0,38)])) ![(1,37),(0,27),(0,27),(18,18)] := by decide

private theorem piece82 : checked node323 9 none ![(1,37),(0,19),(0,19),(0,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece56 (by decide) (by decide)
  · exact transfer piece68 (by decide) (by decide)
  · exact transfer piece80 (by decide) (by decide)
  · exact transfer piece81 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece83 : checked node324 9 none ![(1,19),(0,9),(20,38),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece84 : checked node332 7 (some (2,![(13,15),(0,21),(9,38),(0,38)])) ![(9,19),(8,8),(5,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece85 : checked node336 7 (some (2,![(13,15),(0,21),(9,38),(0,38)])) ![(9,19),(0,25),(8,8),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece86 : checked node26 7 none ![(9,19),(0,25),(5,21),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece87 : checked node324 7 none ![(9,19),(0,12),(22,38),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece88 : checked node1 7 none ![(9,19),(13,25),(22,30),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece89 : checked node337 7 none ![(9,19),(13,19),(31,38),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node365 6 (some (0,![(5,23),(15,31),(25,38),(0,19)])) ![(16,16),(13,33),(23,38),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node377 6 (some (0,![(5,23),(15,31),(25,38),(0,19)])) ![(3,25),(16,16),(23,38),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece92 : checked node34 6 (some (0,![(5,23),(15,31),(25,38),(0,19)])) ![(3,25),(13,33),(23,38),(16,16)] := by decide

private theorem piece93 : checked node378 7 none ![(9,19),(20,25),(31,38),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece90 (by decide) (by decide)
  · exact transfer piece91 (by decide) (by decide)
  · trivial
  · exact transfer piece92 (by decide) (by decide)

private theorem piece94 : checked node379 7 none ![(9,19),(13,25),(31,38),(8,8)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node380 7 none ![(9,19),(13,25),(22,38),(8,8)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node381 7 none ![(9,19),(0,25),(22,38),(8,8)] := splitPiece (transfer piece87 (by decide) (by decide)) (transfer piece95 (by decide) (by decide))

private theorem piece97 : checked node382 7 none ![(9,19),(0,25),(5,38),(8,8)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node383 7 (some (2,![(13,15),(0,21),(9,38),(0,38)])) ![(9,19),(0,25),(5,38),(8,8)] := endPiece (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node384 8 none ![(14,14),(0,17),(13,38),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece84 (by decide) (by decide)
  · exact transfer piece85 (by decide) (by decide)
  · exact transfer piece98 (by decide) (by decide)

private theorem piece100 : checked node385 8 (some (0,![(1,13),(0,15),(15,38),(0,31)])) ![(14,14),(0,17),(13,38),(0,35)] := endPiece (transfer piece99 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece101 : checked node387 8 (some (0,![(1,13),(0,15),(15,38),(0,31)])) ![(1,15),(14,14),(13,38),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece102 : checked node310 8 (some (0,![(1,13),(0,15),(15,38),(0,31)])) ![(1,15),(0,17),(14,14),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece103 : checked node72 5 (some (2,![(1,29),(0,37),(19,38),(33,38)])) ![(18,18),(0,38),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece104 : checked node34 5 (some (2,![(1,29),(0,37),(19,38),(33,38)])) ![(1,33),(18,18),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece105 : checked node389 4 (some (3,![(1,37),(0,25),(13,23),(11,38)])) ![(16,16),(0,27),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece106 : checked node391 4 (some (3,![(1,37),(0,25),(13,23),(11,38)])) ![(1,37),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node422 4 (some (3,![(1,37),(0,25),(13,23),(11,38)])) ![(1,37),(0,27),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece108 : checked node15 4 (some (3,![(1,37),(0,25),(13,23),(11,38)])) ![(1,37),(0,27),(11,25),(16,16)] := by decide

private theorem piece109 : checked node423 5 none ![(1,33),(0,19),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece105 (by decide) (by decide)
  · exact transfer piece106 (by decide) (by decide)
  · exact transfer piece107 (by decide) (by decide)
  · exact transfer piece108 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece110 : checked node2 5 none ![(1,33),(20,38),(18,18),(23,38)] := by decide

private theorem piece111 : checked node424 5 none ![(1,33),(0,38),(18,18),(23,38)] := splitPiece (transfer piece109 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node425 5 (some (2,![(1,29),(0,37),(19,38),(33,38)])) ![(1,33),(0,38),(18,18),(23,38)] := endPiece (transfer piece111 (by decide) (by decide))

private theorem piece113 : checked node426 6 none ![(1,27),(0,33),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece103 (by decide) (by decide)
  · exact transfer piece104 (by decide) (by decide)
  · exact transfer piece112 (by decide) (by decide)
  · trivial

private theorem piece114 : checked node427 6 (some (0,![(1,25),(0,31),(25,35),(0,38)])) ![(1,27),(0,33),(23,37),(38,38)] := endPiece (transfer piece113 (by decide) (by decide))

private theorem piece115 : checked node428 7 none ![(1,21),(0,25),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece114 (by decide) (by decide)

private theorem piece116 : checked node429 7 (some (0,![(1,19),(0,23),(7,38),(3,25)])) ![(1,21),(0,25),(30,30),(0,29)] := endPiece (transfer piece115 (by decide) (by decide))

private theorem piece117 : checked node430 8 none ![(1,15),(0,17),(13,38),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece116 (by decide) (by decide)
  · trivial

private theorem piece118 : checked node431 8 (some (0,![(1,13),(0,15),(15,38),(0,31)])) ![(1,15),(0,17),(13,38),(14,14)] := endPiece (transfer piece117 (by decide) (by decide))

private theorem piece119 : checked node432 9 none ![(1,10),(0,9),(20,38),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece100 (by decide) (by decide)
  · exact transfer piece101 (by decide) (by decide)
  · exact transfer piece102 (by decide) (by decide)
  · exact transfer piece118 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece120 : checked node1 9 none ![(11,19),(0,9),(20,29),(10,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece121 : checked node72 6 (some (2,![(1,33),(0,23),(19,38),(33,38)])) ![(18,18),(0,27),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece122 : checked node34 6 (some (2,![(1,33),(0,23),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece123 : checked node433 5 (some (3,![(1,25),(0,19),(13,23),(11,38)])) ![(16,16),(0,21),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece124 : checked node434 5 (some (3,![(1,25),(0,19),(13,23),(11,38)])) ![(1,25),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece125 : checked node316 5 (some (3,![(1,25),(0,19),(13,23),(11,38)])) ![(1,25),(0,21),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece126 : checked node27 5 (some (3,![(1,25),(0,19),(13,23),(11,38)])) ![(1,25),(0,21),(11,25),(16,16)] := by decide

private theorem piece127 : checked node435 6 none ![(1,19),(0,13),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece123 (by decide) (by decide)
  · exact transfer piece124 (by decide) (by decide)
  · exact transfer piece125 (by decide) (by decide)
  · exact transfer piece126 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece128 : checked node2 6 none ![(1,19),(14,27),(18,18),(23,38)] := by decide

private theorem piece129 : checked node436 6 none ![(1,19),(0,27),(18,18),(23,38)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece128 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece130 : checked node439 6 none ![(20,37),(0,27),(18,18),(23,38)] := by decide

private theorem piece131 : checked node440 6 none ![(1,37),(0,27),(18,18),(23,38)] := splitPiece (transfer piece129 (by decide) (by decide)) (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node441 6 (some (2,![(1,33),(0,23),(19,38),(33,38)])) ![(1,37),(0,27),(18,18),(23,38)] := endPiece (transfer piece131 (by decide) (by decide))

private theorem piece133 : checked node442 7 none ![(1,31),(0,19),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece121 (by decide) (by decide)
  · exact transfer piece122 (by decide) (by decide)
  · exact transfer piece132 (by decide) (by decide)
  · trivial

private theorem piece134 : checked node443 7 (some (0,![(1,29),(0,17),(25,35),(0,38)])) ![(1,31),(0,19),(23,37),(38,38)] := endPiece (transfer piece133 (by decide) (by decide))

private theorem piece135 : checked node444 8 none ![(5,25),(0,11),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece134 (by decide) (by decide)

private theorem piece136 : checked node445 8 (some (0,![(7,23),(0,9),(25,38),(0,25)])) ![(5,25),(0,11),(30,30),(0,29)] := endPiece (transfer piece135 (by decide) (by decide))

private theorem piece137 : checked node446 9 none ![(11,19),(0,4),(30,38),(10,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece136 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece138 : checked node451 8 (some (0,![(7,19),(0,9),(25,38),(3,31)])) ![(14,14),(0,11),(23,38),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece139 : checked node72 5 (some (2,![(1,35),(0,31),(19,38),(33,38)])) ![(18,18),(0,35),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece140 : checked node34 5 (some (2,![(1,35),(0,31),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node453 4 (some (3,![(1,25),(0,23),(13,23),(11,38)])) ![(16,16),(0,25),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node434 4 (some (3,![(1,25),(0,23),(13,23),(11,38)])) ![(1,25),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece143 : checked node474 4 (some (3,![(1,25),(0,23),(13,23),(11,38)])) ![(1,25),(0,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece144 : checked node27 4 (some (3,![(1,25),(0,23),(13,23),(11,38)])) ![(1,25),(0,25),(11,25),(16,16)] := by decide

private theorem piece145 : checked node475 5 none ![(1,19),(0,17),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece141 (by decide) (by decide)
  · exact transfer piece142 (by decide) (by decide)
  · exact transfer piece143 (by decide) (by decide)
  · exact transfer piece144 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece146 : checked node2 5 none ![(1,19),(18,35),(18,18),(23,38)] := by decide

private theorem piece147 : checked node476 5 none ![(1,19),(0,35),(18,18),(23,38)] := splitPiece (transfer piece145 (by decide) (by decide)) (transfer piece146 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece148 : checked node479 5 none ![(20,37),(0,35),(18,18),(23,38)] := by decide

private theorem piece149 : checked node480 5 none ![(1,37),(0,35),(18,18),(23,38)] := splitPiece (transfer piece147 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

private theorem piece150 : checked node481 5 (some (2,![(1,35),(0,31),(19,38),(33,38)])) ![(1,37),(0,35),(18,18),(23,38)] := endPiece (transfer piece149 (by decide) (by decide))

private theorem piece151 : checked node482 6 none ![(1,33),(0,27),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece139 (by decide) (by decide)
  · exact transfer piece140 (by decide) (by decide)
  · exact transfer piece150 (by decide) (by decide)
  · trivial

private theorem piece152 : checked node483 6 (some (0,![(1,31),(0,25),(25,35),(0,38)])) ![(1,33),(0,27),(23,37),(38,38)] := endPiece (transfer piece151 (by decide) (by decide))

private theorem piece153 : checked node484 7 none ![(1,27),(0,19),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece152 (by decide) (by decide)

private theorem piece154 : checked node485 7 (some (0,![(1,25),(0,17),(17,38),(3,25)])) ![(1,27),(0,19),(30,30),(0,29)] := endPiece (transfer piece153 (by decide) (by decide))

private theorem piece155 : checked node486 8 none ![(5,21),(0,11),(23,38),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece154 (by decide) (by decide)
  · trivial

private theorem piece156 : checked node487 8 (some (0,![(7,19),(0,9),(25,38),(3,31)])) ![(5,21),(0,11),(23,38),(14,14)] := endPiece (transfer piece155 (by decide) (by decide))

private theorem piece157 : checked node488 9 none ![(11,15),(0,4),(30,38),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece138 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece156 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece158 : checked node330 6 (some (2,![(3,33),(0,19),(11,38),(0,5)])) ![(20,20),(0,23),(7,38),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece159 : checked node493 6 none ![(1,19),(20,20),(7,38),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece160 : checked node0 5 none ![(22,22),(13,27),(0,19),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece161 : checked node510 5 none ![(22,22),(13,27),(0,9),(16,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece162 : checked node512 5 none ![(22,22),(13,27),(0,9),(24,31)] := by decide

private theorem piece163 : checked node513 5 none ![(22,22),(13,27),(0,9),(16,31)] := splitPiece (transfer piece161 (by decide) (by decide)) (transfer piece162 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece164 : checked node2 5 none ![(22,22),(13,27),(10,19),(16,31)] := by decide

private theorem piece165 : checked node514 5 none ![(22,22),(13,27),(0,19),(16,31)] := splitPiece (transfer piece163 (by decide) (by decide)) (transfer piece164 (by decide) (by decide))

private theorem piece166 : checked node515 5 none ![(22,22),(13,27),(0,19),(0,31)] := splitPiece (transfer piece160 (by decide) (by decide)) (transfer piece165 (by decide) (by decide))

private theorem piece167 : checked node516 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(22,22),(13,27),(0,19),(0,31)] := endPiece (transfer piece166 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece168 : checked node544 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(22,22),(13,27),(20,38),(0,31)] := by decide

private theorem piece169 : checked node545 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(22,22),(13,27),(0,38),(0,31)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece170 : checked node556 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(15,37),(22,22),(0,38),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece171 : checked node557 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(15,37),(13,27),(22,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece172 : checked node559 5 (some (3,![(15,37),(15,25),(1,38),(0,27)])) ![(15,37),(13,27),(0,38),(22,22)] := by decide

private theorem piece173 : checked node560 6 none ![(20,37),(20,20),(7,38),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece169 (by decide) (by decide)
  · exact transfer piece170 (by decide) (by decide)
  · exact transfer piece171 (by decide) (by decide)
  · exact transfer piece172 (by decide) (by decide)

private theorem piece174 : checked node561 6 none ![(1,37),(20,20),(7,38),(0,15)] := splitPiece (transfer piece159 (by decide) (by decide)) (transfer piece173 (by decide) (by decide))

private theorem piece175 : checked node562 6 (some (2,![(3,33),(0,19),(11,38),(0,5)])) ![(1,37),(20,20),(7,38),(0,15)] := endPiece (transfer piece174 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece176 : checked node15 6 (some (2,![(3,33),(0,19),(11,38),(0,5)])) ![(1,37),(0,23),(20,20),(0,15)] := by decide

private theorem piece177 : checked node563 7 none ![(5,31),(1,15),(15,38),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece158 (by decide) (by decide)
  · exact transfer piece175 (by decide) (by decide)
  · exact transfer piece176 (by decide) (by decide)
  · trivial

private theorem piece178 : checked node564 7 (some (0,![(7,29),(3,13),(17,38),(0,38)])) ![(5,31),(1,15),(15,38),(0,0)] := endPiece (transfer piece177 (by decide) (by decide))

private theorem piece179 : checked node565 8 none ![(11,25),(8,8),(23,38),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece178 (by decide) (by decide)

private theorem piece180 : checked node566 8 (some (0,![(13,23),(0,9),(25,38),(3,31)])) ![(11,25),(8,8),(23,38),(0,35)] := endPiece (transfer piece179 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece181 : checked node72 5 (some (2,![(1,37),(0,29),(19,38),(33,38)])) ![(18,18),(0,33),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece182 : checked node34 5 (some (2,![(1,37),(0,29),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece183 : checked node568 4 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(16,16),(0,23),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece184 : checked node434 4 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece185 : checked node576 4 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(0,23),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece186 : checked node27 4 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(0,23),(11,25),(16,16)] := by decide

private theorem piece187 : checked node577 5 none ![(1,19),(0,16),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece183 (by decide) (by decide)
  · exact transfer piece184 (by decide) (by decide)
  · exact transfer piece185 (by decide) (by decide)
  · exact transfer piece186 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece188 : checked node2 5 none ![(1,19),(17,33),(18,18),(23,38)] := by decide

private theorem piece189 : checked node578 5 none ![(1,19),(0,33),(18,18),(23,38)] := splitPiece (transfer piece187 (by decide) (by decide)) (transfer piece188 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece190 : checked node581 5 none ![(20,37),(0,33),(18,18),(23,38)] := by decide

private theorem piece191 : checked node582 5 none ![(1,37),(0,33),(18,18),(23,38)] := splitPiece (transfer piece189 (by decide) (by decide)) (transfer piece190 (by decide) (by decide))

private theorem piece192 : checked node583 5 (some (2,![(1,37),(0,29),(19,38),(33,38)])) ![(1,37),(0,33),(18,18),(23,38)] := endPiece (transfer piece191 (by decide) (by decide))

private theorem piece193 : checked node584 6 none ![(1,35),(0,25),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece181 (by decide) (by decide)
  · exact transfer piece182 (by decide) (by decide)
  · exact transfer piece192 (by decide) (by decide)
  · trivial

private theorem piece194 : checked node585 6 (some (0,![(3,33),(0,23),(25,35),(0,38)])) ![(1,35),(0,25),(23,37),(38,38)] := endPiece (transfer piece193 (by decide) (by decide))

private theorem piece195 : checked node586 7 none ![(7,29),(0,17),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece194 (by decide) (by decide)

private theorem piece196 : checked node587 7 (some (0,![(9,27),(0,15),(19,38),(0,25)])) ![(7,29),(0,17),(30,30),(0,29)] := endPiece (transfer piece195 (by decide) (by decide))

private theorem piece197 : checked node588 8 none ![(13,23),(0,9),(25,38),(3,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece196 (by decide) (by decide)
  · trivial

private theorem piece198 : checked node589 8 (some (0,![(13,23),(0,9),(25,38),(3,31)])) ![(11,25),(0,11),(23,38),(8,8)] := midPiece (transfer piece197 (by decide) (by decide))

private theorem piece199 : checked node590 9 none ![(16,19),(0,4),(30,38),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece180 (by decide) (by decide)
  · trivial
  · exact transfer piece198 (by decide) (by decide)

private theorem piece200 : checked node591 9 none ![(11,19),(0,4),(30,38),(15,19)] := splitPiece (transfer piece157 (by decide) (by decide)) (transfer piece199 (by decide) (by decide))

private theorem piece201 : checked node592 9 none ![(11,19),(0,4),(30,38),(10,19)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece200 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece202 : checked node72 6 (some (2,![(1,33),(0,29),(19,38),(33,38)])) ![(18,18),(0,33),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece203 : checked node34 6 (some (2,![(1,33),(0,29),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece204 : checked node568 5 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(16,16),(0,23),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece205 : checked node434 5 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece206 : checked node576 5 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(0,23),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece207 : checked node27 5 (some (3,![(1,25),(0,21),(13,23),(11,38)])) ![(1,25),(0,23),(11,25),(16,16)] := by decide

private theorem piece208 : checked node577 6 none ![(1,19),(0,16),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece204 (by decide) (by decide)
  · exact transfer piece205 (by decide) (by decide)
  · exact transfer piece206 (by decide) (by decide)
  · exact transfer piece207 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece209 : checked node2 6 none ![(1,19),(17,33),(18,18),(23,38)] := by decide

private theorem piece210 : checked node578 6 none ![(1,19),(0,33),(18,18),(23,38)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece209 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece211 : checked node581 6 none ![(20,37),(0,33),(18,18),(23,38)] := by decide

private theorem piece212 : checked node582 6 none ![(1,37),(0,33),(18,18),(23,38)] := splitPiece (transfer piece210 (by decide) (by decide)) (transfer piece211 (by decide) (by decide))

private theorem piece213 : checked node583 6 (some (2,![(1,33),(0,29),(19,38),(33,38)])) ![(1,37),(0,33),(18,18),(23,38)] := endPiece (transfer piece212 (by decide) (by decide))

private theorem piece214 : checked node584 7 none ![(1,31),(0,25),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece202 (by decide) (by decide)
  · exact transfer piece203 (by decide) (by decide)
  · exact transfer piece213 (by decide) (by decide)
  · trivial

private theorem piece215 : checked node585 7 (some (0,![(1,29),(0,23),(25,35),(0,38)])) ![(1,31),(0,25),(23,37),(38,38)] := endPiece (transfer piece214 (by decide) (by decide))

private theorem piece216 : checked node586 8 none ![(5,25),(0,17),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece215 (by decide) (by decide)

private theorem piece217 : checked node587 8 (some (0,![(7,23),(0,15),(25,38),(0,25)])) ![(5,25),(0,17),(30,30),(0,29)] := endPiece (transfer piece216 (by decide) (by decide))

private theorem piece218 : checked node588 9 none ![(11,19),(5,9),(30,38),(10,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece217 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece219 : checked node448 7 (some (0,![(11,17),(0,23),(17,38),(0,38)])) ![(9,19),(8,8),(15,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece220 : checked node324 7 none ![(9,19),(0,12),(15,38),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece221 : checked node26 7 none ![(9,19),(13,25),(15,26),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece222 : checked node337 7 none ![(9,19),(13,19),(27,38),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece223 : checked node604 6 none ![(16,16),(13,33),(19,38),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece224 : checked node610 6 none ![(16,16),(13,33),(19,38),(12,23)] := by decide

private theorem piece225 : checked node611 6 none ![(16,16),(13,33),(19,38),(0,23)] := splitPiece (transfer piece223 (by decide) (by decide)) (transfer piece224 (by decide) (by decide))

private theorem piece226 : checked node612 6 (some (0,![(5,23),(15,31),(21,38),(0,19)])) ![(16,16),(13,33),(19,38),(0,23)] := endPiece (transfer piece225 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece227 : checked node377 6 (some (0,![(5,23),(15,31),(21,38),(0,19)])) ![(3,25),(16,16),(19,38),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece228 : checked node34 6 (some (0,![(5,23),(15,31),(21,38),(0,19)])) ![(3,25),(13,33),(19,38),(16,16)] := by decide

private theorem piece229 : checked node613 7 none ![(9,19),(20,25),(27,38),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece226 (by decide) (by decide)
  · exact transfer piece227 (by decide) (by decide)
  · trivial
  · exact transfer piece228 (by decide) (by decide)

private theorem piece230 : checked node614 7 none ![(9,19),(13,25),(27,38),(8,8)] := splitPiece (transfer piece222 (by decide) (by decide)) (transfer piece229 (by decide) (by decide))

private theorem piece231 : checked node615 7 none ![(9,19),(13,25),(15,38),(8,8)] := splitPiece (transfer piece221 (by decide) (by decide)) (transfer piece230 (by decide) (by decide))

private theorem piece232 : checked node616 7 none ![(9,19),(0,25),(15,38),(8,8)] := splitPiece (transfer piece220 (by decide) (by decide)) (transfer piece231 (by decide) (by decide))

private theorem piece233 : checked node617 7 (some (0,![(11,17),(0,23),(17,38),(0,38)])) ![(9,19),(0,25),(15,38),(8,8)] := endPiece (transfer piece232 (by decide) (by decide))

private theorem piece234 : checked node618 8 none ![(14,14),(0,17),(23,38),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece219 (by decide) (by decide)
  · trivial
  · exact transfer piece233 (by decide) (by decide)

private theorem piece235 : checked node619 8 (some (0,![(7,19),(0,15),(25,38),(3,31)])) ![(14,14),(0,17),(23,38),(0,35)] := endPiece (transfer piece234 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece236 : checked node621 8 (some (0,![(7,19),(0,15),(25,38),(3,31)])) ![(5,21),(14,14),(23,38),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece237 : checked node72 5 (some (2,![(1,35),(0,37),(19,38),(33,38)])) ![(18,18),(0,38),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece238 : checked node34 5 (some (2,![(1,35),(0,37),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

private theorem piece239 : checked node423 5 none ![(1,37),(0,19),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece105 (by decide) (by decide)
  · exact transfer piece106 (by decide) (by decide)
  · exact transfer piece107 (by decide) (by decide)
  · exact transfer piece108 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece240 : checked node2 5 none ![(1,37),(20,38),(18,18),(23,38)] := by decide

private theorem piece241 : checked node424 5 none ![(1,37),(0,38),(18,18),(23,38)] := splitPiece (transfer piece239 (by decide) (by decide)) (transfer piece240 (by decide) (by decide))

private theorem piece242 : checked node425 5 (some (2,![(1,35),(0,37),(19,38),(33,38)])) ![(1,37),(0,38),(18,18),(23,38)] := endPiece (transfer piece241 (by decide) (by decide))

private theorem piece243 : checked node426 6 none ![(1,33),(0,33),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece237 (by decide) (by decide)
  · exact transfer piece238 (by decide) (by decide)
  · exact transfer piece242 (by decide) (by decide)
  · trivial

private theorem piece244 : checked node427 6 (some (0,![(1,31),(0,31),(25,35),(0,38)])) ![(1,33),(0,33),(23,37),(38,38)] := endPiece (transfer piece243 (by decide) (by decide))

private theorem piece245 : checked node428 7 none ![(1,27),(0,25),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece244 (by decide) (by decide)

private theorem piece246 : checked node429 7 (some (0,![(1,25),(0,23),(17,38),(3,25)])) ![(1,27),(0,25),(30,30),(0,29)] := endPiece (transfer piece245 (by decide) (by decide))

private theorem piece247 : checked node430 8 none ![(5,21),(0,17),(23,38),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece246 (by decide) (by decide)
  · trivial

private theorem piece248 : checked node431 8 (some (0,![(7,19),(0,15),(25,38),(3,31)])) ![(5,21),(0,17),(23,38),(14,14)] := endPiece (transfer piece247 (by decide) (by decide))

private theorem piece249 : checked node622 9 none ![(11,15),(5,9),(30,38),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece235 (by decide) (by decide)
  · exact transfer piece236 (by decide) (by decide)
  · trivial
  · exact transfer piece248 (by decide) (by decide)

private theorem piece250 : checked node566 8 (some (0,![(13,23),(0,15),(25,38),(3,31)])) ![(11,25),(8,8),(23,38),(0,35)] := endPiece (transfer piece179 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece251 : checked node72 5 (some (2,![(1,37),(0,35),(19,38),(33,38)])) ![(18,18),(0,38),(15,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece252 : checked node34 5 (some (2,![(1,37),(0,35),(19,38),(33,38)])) ![(1,37),(18,18),(15,38),(23,38)] := by decide

private theorem piece253 : checked node425 5 (some (2,![(1,37),(0,35),(19,38),(33,38)])) ![(1,37),(0,38),(18,18),(23,38)] := endPiece (transfer piece241 (by decide) (by decide))

private theorem piece254 : checked node426 6 none ![(1,35),(0,31),(23,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece251 (by decide) (by decide)
  · exact transfer piece252 (by decide) (by decide)
  · exact transfer piece253 (by decide) (by decide)
  · trivial

private theorem piece255 : checked node427 6 (some (0,![(3,33),(0,29),(25,35),(0,38)])) ![(1,35),(0,31),(23,37),(38,38)] := endPiece (transfer piece254 (by decide) (by decide))

private theorem piece256 : checked node428 7 none ![(7,29),(0,23),(30,30),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece255 (by decide) (by decide)

private theorem piece257 : checked node429 7 (some (0,![(9,27),(0,21),(19,38),(0,25)])) ![(7,29),(0,23),(30,30),(0,29)] := endPiece (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node430 8 none ![(13,23),(0,15),(25,38),(3,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece257 (by decide) (by decide)
  · trivial

private theorem piece259 : checked node623 8 (some (0,![(13,23),(0,15),(25,38),(3,31)])) ![(11,25),(0,17),(23,38),(8,8)] := midPiece (transfer piece258 (by decide) (by decide))

private theorem piece260 : checked node624 9 none ![(16,19),(5,9),(30,38),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece250 (by decide) (by decide)
  · trivial
  · exact transfer piece259 (by decide) (by decide)

private theorem piece261 : checked node625 9 none ![(11,19),(5,9),(30,38),(15,19)] := splitPiece (transfer piece249 (by decide) (by decide)) (transfer piece260 (by decide) (by decide))

private theorem piece262 : checked node626 9 none ![(11,19),(5,9),(30,38),(10,19)] := splitPiece (transfer piece218 (by decide) (by decide)) (transfer piece261 (by decide) (by decide))

private theorem piece263 : checked node627 9 none ![(11,19),(0,9),(30,38),(10,19)] := splitPiece (transfer piece201 (by decide) (by decide)) (transfer piece262 (by decide) (by decide))

private theorem piece264 : checked node628 9 none ![(11,19),(0,9),(20,38),(10,19)] := splitPiece (transfer piece120 (by decide) (by decide)) (transfer piece263 (by decide) (by decide))

private theorem piece265 : checked node629 9 none ![(1,19),(0,9),(20,38),(10,19)] := splitPiece (transfer piece119 (by decide) (by decide)) (transfer piece264 (by decide) (by decide))

private theorem piece266 : checked node630 9 none ![(1,19),(0,9),(20,38),(0,19)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece265 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece267 : checked node337 9 none ![(1,19),(10,19),(20,38),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece268 : checked node50 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,15),(3,27),(13,25),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece269 : checked node633 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,15),(3,15),(26,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece270 : checked node642 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,8),(16,27),(26,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece271 : checked node642 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(9,15),(16,27),(26,38),(0,0)] := by decide

private theorem piece272 : checked node643 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,15),(16,27),(26,38),(0,0)] := splitPiece (transfer piece270 (by decide) (by decide)) (transfer piece271 (by decide) (by decide))

private theorem piece273 : checked node644 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,15),(3,27),(26,38),(0,0)] := splitPiece (transfer piece269 (by decide) (by decide)) (transfer piece272 (by decide) (by decide))

private theorem piece274 : checked node645 8 (some (4,![(1,11),(9,21),(19,38),(7,23)])) ![(1,15),(3,27),(13,38),(0,0)] := splitPiece (transfer piece268 (by decide) (by decide)) (transfer piece273 (by decide) (by decide))

private theorem piece275 : checked node646 9 none ![(1,10),(10,19),(20,38),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece274 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece276 : checked node649 9 none ![(11,19),(10,19),(20,38),(10,19)] := by decide

private theorem piece277 : checked node650 9 none ![(1,19),(10,19),(20,38),(10,19)] := splitPiece (transfer piece275 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node651 9 none ![(1,19),(10,19),(20,38),(0,19)] := splitPiece (transfer piece267 (by decide) (by decide)) (transfer piece277 (by decide) (by decide))

private theorem piece279 : checked node652 9 none ![(1,19),(0,19),(20,38),(0,19)] := splitPiece (transfer piece266 (by decide) (by decide)) (transfer piece278 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece280 : checked node656 7 (some (4,![(23,25),(0,29),(11,38),(0,38)])) ![(19,29),(30,30),(5,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece281 : checked node667 7 (some (4,![(23,25),(0,29),(11,38),(0,38)])) ![(19,29),(0,35),(30,30),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece282 : checked node678 6 none ![(22,22),(0,25),(0,14),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece283 : checked node690 6 none ![(22,22),(0,25),(15,29),(15,38)] := by decide

private theorem piece284 : checked node691 6 none ![(22,22),(0,25),(0,29),(15,38)] := splitPiece (transfer piece282 (by decide) (by decide)) (transfer piece283 (by decide) (by decide))

private theorem piece285 : checked node692 6 (some (4,![(17,31),(0,19),(3,23),(27,33)])) ![(22,22),(0,25),(0,29),(15,38)] := endPiece (transfer piece284 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece286 : checked node701 6 (some (4,![(17,31),(0,19),(3,23),(27,33)])) ![(13,35),(22,22),(0,29),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece287 : checked node709 6 (some (4,![(17,31),(0,19),(3,23),(27,33)])) ![(13,35),(0,25),(22,22),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece288 : checked node15 6 (some (4,![(17,31),(0,19),(3,23),(27,33)])) ![(13,35),(0,25),(0,29),(22,22)] := by decide

private theorem piece289 : checked node710 7 none ![(19,29),(0,17),(5,21),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece285 (by decide) (by decide)
  · exact transfer piece286 (by decide) (by decide)
  · exact transfer piece287 (by decide) (by decide)
  · exact transfer piece288 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece290 : checked node123 7 none ![(19,29),(0,17),(22,38),(30,30)] := by decide

private theorem piece291 : checked node711 7 none ![(19,29),(0,17),(5,38),(30,30)] := splitPiece (transfer piece289 (by decide) (by decide)) (transfer piece290 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece292 : checked node222 7 none ![(19,29),(18,35),(5,38),(30,30)] := by decide

private theorem piece293 : checked node712 7 none ![(19,29),(0,35),(5,38),(30,30)] := splitPiece (transfer piece291 (by decide) (by decide)) (transfer piece292 (by decide) (by decide))

private theorem piece294 : checked node713 7 (some (4,![(23,25),(0,29),(11,38),(0,38)])) ![(19,29),(0,35),(5,38),(30,30)] := endPiece (transfer piece293 (by decide) (by decide))

private theorem piece295 : checked node714 8 none ![(24,24),(0,27),(13,38),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece280 (by decide) (by decide)
  · exact transfer piece281 (by decide) (by decide)
  · exact transfer piece294 (by decide) (by decide)

private theorem piece296 : checked node715 8 (some (0,![(17,37),(0,25),(15,38),(0,31)])) ![(24,24),(0,27),(13,38),(0,35)] := endPiece (transfer piece295 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece297 : checked node739 8 (some (0,![(17,37),(0,25),(15,38),(0,31)])) ![(15,37),(24,24),(13,38),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece298 : checked node751 8 (some (0,![(17,37),(0,25),(15,38),(0,31)])) ![(15,37),(0,27),(24,24),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece299 : checked node328 6 (some (0,![(5,37),(3,13),(0,38),(0,38)])) ![(3,37),(1,15),(0,0),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece300 : checked node330 5 (some (2,![(1,37),(0,19),(0,38),(0,5)])) ![(20,20),(0,23),(0,38),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece301 : checked node1 5 none ![(1,37),(20,20),(0,19),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece302 : checked node753 4 (some (3,![(1,37),(15,25),(15,38),(0,27)])) ![(22,22),(13,27),(13,38),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece303 : checked node780 4 (some (3,![(1,37),(15,25),(15,38),(0,27)])) ![(1,37),(22,22),(13,38),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece304 : checked node782 4 (some (3,![(1,37),(15,25),(15,38),(0,27)])) ![(1,37),(13,27),(22,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece305 : checked node34 4 (some (3,![(1,37),(15,25),(15,38),(0,27)])) ![(1,37),(13,27),(13,38),(22,22)] := by decide

private theorem piece306 : checked node783 5 none ![(1,37),(20,20),(20,38),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece302 (by decide) (by decide)
  · exact transfer piece303 (by decide) (by decide)
  · exact transfer piece304 (by decide) (by decide)
  · exact transfer piece305 (by decide) (by decide)

private theorem piece307 : checked node784 5 none ![(1,37),(20,20),(0,38),(0,15)] := splitPiece (transfer piece301 (by decide) (by decide)) (transfer piece306 (by decide) (by decide))

private theorem piece308 : checked node785 5 (some (2,![(1,37),(0,19),(0,38),(0,5)])) ![(1,37),(20,20),(0,38),(0,15)] := endPiece (transfer piece307 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece309 : checked node15 5 (some (2,![(1,37),(0,19),(0,38),(0,5)])) ![(1,37),(0,23),(20,20),(0,15)] := by decide

private theorem piece310 : checked node786 6 none ![(3,37),(1,15),(0,38),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece300 (by decide) (by decide)
  · exact transfer piece308 (by decide) (by decide)
  · exact transfer piece309 (by decide) (by decide)
  · trivial

private theorem piece311 : checked node787 6 (some (0,![(5,37),(3,13),(0,38),(0,38)])) ![(3,37),(1,15),(0,38),(0,0)] := endPiece (transfer piece310 (by decide) (by decide))

private theorem piece312 : checked node788 7 none ![(9,37),(8,8),(5,38),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece299 (by decide) (by decide)
  · exact transfer piece311 (by decide) (by decide)

private theorem piece313 : checked node789 7 (some (1,![(11,37),(0,31),(9,38),(17,31)])) ![(9,37),(8,8),(5,38),(9,38)] := endPiece (transfer piece312 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece314 : checked node801 7 (some (1,![(11,37),(0,31),(9,38),(17,31)])) ![(9,37),(0,35),(8,8),(9,38)] := by decide

private theorem piece315 : checked node802 8 none ![(15,37),(0,27),(13,38),(24,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece313 (by decide) (by decide)
  · exact transfer piece314 (by decide) (by decide)
  · trivial

private theorem piece316 : checked node803 8 (some (0,![(17,37),(0,25),(15,38),(0,31)])) ![(15,37),(0,27),(13,38),(24,24)] := endPiece (transfer piece315 (by decide) (by decide))

private theorem piece317 : checked node804 9 none ![(20,37),(0,19),(20,38),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece296 (by decide) (by decide)
  · exact transfer piece297 (by decide) (by decide)
  · exact transfer piece298 (by decide) (by decide)
  · exact transfer piece316 (by decide) (by decide)

private theorem piece318 : checked node805 9 none ![(1,37),(0,19),(20,38),(0,19)] := splitPiece (transfer piece279 (by decide) (by decide)) (transfer piece317 (by decide) (by decide))

private theorem piece319 : checked node384 8 none ![(14,14),(0,17),(13,38),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece84 (by decide) (by decide)
  · exact transfer piece85 (by decide) (by decide)
  · exact transfer piece98 (by decide) (by decide)

private theorem piece320 : checked node385 8 (some (4,![(1,11),(0,11),(19,38),(17,38)])) ![(14,14),(0,17),(13,38),(5,38)] := endPiece (transfer piece319 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece321 : checked node95 8 (some (4,![(1,11),(0,11),(19,38),(17,38)])) ![(1,15),(14,14),(13,38),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece322 : checked node310 8 (some (4,![(1,11),(0,11),(19,38),(17,38)])) ![(1,15),(0,17),(14,14),(5,38)] := by decide

private theorem piece323 : checked node431 8 (some (4,![(1,11),(0,11),(19,38),(17,38)])) ![(1,15),(0,17),(13,38),(14,14)] := endPiece (transfer piece117 (by decide) (by decide))

private theorem piece324 : checked node806 9 none ![(1,10),(0,9),(20,38),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece320 (by decide) (by decide)
  · exact transfer piece321 (by decide) (by decide)
  · exact transfer piece322 (by decide) (by decide)
  · exact transfer piece323 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece325 : checked node810 6 none ![(9,18),(8,8),(1,19),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece326 : checked node0 5 none ![(22,22),(1,15),(0,27),(1,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece327 : checked node811 5 none ![(22,22),(1,15),(0,13),(20,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece328 : checked node828 5 none ![(22,22),(1,15),(14,27),(20,38)] := by decide

private theorem piece329 : checked node829 5 none ![(22,22),(1,15),(0,27),(20,38)] := splitPiece (transfer piece327 (by decide) (by decide)) (transfer piece328 (by decide) (by decide))

private theorem piece330 : checked node830 5 none ![(22,22),(1,15),(0,27),(1,38)] := splitPiece (transfer piece326 (by decide) (by decide)) (transfer piece329 (by decide) (by decide))

private theorem piece331 : checked node831 5 (some (1,![(15,31),(5,11),(0,23),(9,35)])) ![(22,22),(1,15),(0,27),(1,38)] := endPiece (transfer piece330 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece332 : checked node840 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(9,23),(8,8),(11,31),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece333 : checked node849 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(24,37),(8,8),(11,31),(0,19)] := by decide

private theorem piece334 : checked node850 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(9,37),(8,8),(11,31),(0,19)] := splitPiece (transfer piece332 (by decide) (by decide)) (transfer piece333 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece335 : checked node34 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(9,37),(8,8),(11,31),(20,38)] := by decide

private theorem piece336 : checked node851 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(9,37),(8,8),(11,31),(0,38)] := splitPiece (transfer piece334 (by decide) (by decide)) (transfer piece335 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece337 : checked node21 4 (some (3,![(9,37),(0,17),(13,29),(0,38)])) ![(9,37),(0,19),(11,31),(8,8)] := by decide

private theorem piece338 : checked node852 5 none ![(15,31),(5,11),(19,23),(9,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece336 (by decide) (by decide)
  · trivial
  · exact transfer piece337 (by decide) (by decide)

private theorem piece339 : checked node853 5 (some (1,![(15,31),(5,11),(0,23),(9,35)])) ![(13,33),(1,15),(22,22),(1,38)] := midPiece (transfer piece338 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece340 : checked node15 5 (some (1,![(15,31),(5,11),(0,23),(9,35)])) ![(13,33),(1,15),(0,27),(22,22)] := by decide

private theorem piece341 : checked node854 6 none ![(19,27),(8,8),(1,19),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece331 (by decide) (by decide)
  · trivial
  · exact transfer piece339 (by decide) (by decide)
  · exact transfer piece340 (by decide) (by decide)

private theorem piece342 : checked node855 6 none ![(9,27),(8,8),(1,19),(17,27)] := splitPiece (transfer piece325 (by decide) (by decide)) (transfer piece341 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece343 : checked node810 6 none ![(9,18),(8,8),(1,19),(28,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece344 : checked node811 5 none ![(22,22),(1,15),(0,13),(13,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece345 : checked node857 5 none ![(22,22),(1,15),(14,27),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece346 : checked node825 5 none ![(22,22),(1,15),(14,27),(26,38)] := by decide

private theorem piece347 : checked node858 5 none ![(22,22),(1,15),(14,27),(13,38)] := splitPiece (transfer piece345 (by decide) (by decide)) (transfer piece346 (by decide) (by decide))

private theorem piece348 : checked node859 5 none ![(22,22),(1,15),(0,27),(13,38)] := splitPiece (transfer piece344 (by decide) (by decide)) (transfer piece347 (by decide) (by decide))

private theorem piece349 : checked node860 5 (some (1,![(15,31),(5,11),(0,23),(21,38)])) ![(22,22),(1,15),(0,27),(13,38)] := endPiece (transfer piece348 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece350 : checked node873 5 (some (1,![(15,31),(5,11),(0,23),(21,38)])) ![(13,33),(1,15),(22,22),(13,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece351 : checked node15 5 (some (1,![(15,31),(5,11),(0,23),(21,38)])) ![(13,33),(1,15),(0,27),(22,22)] := by decide

private theorem piece352 : checked node874 6 none ![(19,27),(8,8),(1,19),(28,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece349 (by decide) (by decide)
  · trivial
  · exact transfer piece350 (by decide) (by decide)
  · exact transfer piece351 (by decide) (by decide)

private theorem piece353 : checked node875 6 none ![(9,27),(8,8),(1,19),(28,38)] := splitPiece (transfer piece343 (by decide) (by decide)) (transfer piece352 (by decide) (by decide))

private theorem piece354 : checked node876 6 none ![(9,27),(8,8),(1,19),(17,38)] := splitPiece (transfer piece342 (by decide) (by decide)) (transfer piece353 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece355 : checked node2 6 none ![(9,27),(8,8),(20,38),(17,38)] := by decide

private theorem piece356 : checked node877 6 none ![(9,27),(8,8),(1,38),(17,38)] := splitPiece (transfer piece354 (by decide) (by decide)) (transfer piece355 (by decide) (by decide))

private theorem piece357 : checked node878 6 (some (0,![(11,25),(0,27),(3,38),(21,38)])) ![(9,27),(8,8),(1,38),(17,38)] := endPiece (transfer piece356 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece358 : checked node885 6 (some (0,![(11,25),(0,27),(3,38),(21,38)])) ![(9,27),(0,29),(8,8),(17,38)] := by decide

private theorem piece359 : checked node886 7 none ![(15,21),(0,21),(9,38),(33,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece357 (by decide) (by decide)
  · exact transfer piece358 (by decide) (by decide)
  · trivial

private theorem piece360 : checked node887 7 (some (2,![(3,27),(0,21),(9,38),(33,38)])) ![(18,18),(0,25),(5,38),(23,38)] := midPiece (transfer piece359 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece361 : checked node95 7 (some (2,![(3,27),(0,21),(9,38),(33,38)])) ![(1,31),(18,18),(5,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece362 : checked node889 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(16,16),(0,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece363 : checked node1 6 none ![(16,16),(17,25),(11,25),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece364 : checked node909 6 none ![(16,16),(26,33),(11,25),(7,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece365 : checked node912 6 none ![(16,16),(26,33),(11,25),(15,22)] := by decide

private theorem piece366 : checked node913 6 none ![(16,16),(26,33),(11,25),(7,22)] := splitPiece (transfer piece364 (by decide) (by decide)) (transfer piece365 (by decide) (by decide))

private theorem piece367 : checked node914 6 none ![(16,16),(17,33),(11,25),(7,22)] := splitPiece (transfer piece363 (by decide) (by decide)) (transfer piece366 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece368 : checked node2 6 none ![(16,16),(17,33),(11,25),(23,38)] := by decide

private theorem piece369 : checked node915 6 none ![(16,16),(17,33),(11,25),(7,38)] := splitPiece (transfer piece367 (by decide) (by decide)) (transfer piece368 (by decide) (by decide))

private theorem piece370 : checked node916 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(16,16),(17,33),(11,25),(7,38)] := endPiece (transfer piece369 (by decide) (by decide))

private theorem piece371 : checked node917 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(16,16),(0,33),(11,25),(7,38)] := splitPiece (transfer piece362 (by decide) (by decide)) (transfer piece370 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece372 : checked node434 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(1,21),(16,16),(11,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece373 : checked node930 5 (some (4,![(1,23),(0,35),(15,17),(3,38)])) ![(8,8),(0,38),(9,23),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece374 : checked node403 5 (some (4,![(1,23),(0,35),(15,17),(3,38)])) ![(1,27),(8,8),(9,23),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece375 : checked node942 5 (some (4,![(1,23),(0,35),(15,17),(3,38)])) ![(1,27),(0,38),(9,23),(8,8)] := by decide

private theorem piece376 : checked node943 6 none ![(1,21),(0,33),(16,16),(7,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece373 (by decide) (by decide)
  · exact transfer piece374 (by decide) (by decide)
  · trivial
  · exact transfer piece375 (by decide) (by decide)

private theorem piece377 : checked node944 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(1,21),(0,33),(16,16),(7,38)] := endPiece (transfer piece376 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece378 : checked node946 6 (some (3,![(1,21),(0,31),(13,23),(11,38)])) ![(1,21),(0,33),(11,25),(16,16)] := by decide

private theorem piece379 : checked node947 7 none ![(1,16),(0,25),(18,18),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece371 (by decide) (by decide)
  · exact transfer piece372 (by decide) (by decide)
  · exact transfer piece377 (by decide) (by decide)
  · exact transfer piece378 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece380 : checked node948 7 none ![(17,31),(0,25),(18,18),(23,38)] := by decide

private theorem piece381 : checked node949 7 none ![(1,31),(0,25),(18,18),(23,38)] := splitPiece (transfer piece379 (by decide) (by decide)) (transfer piece380 (by decide) (by decide))

private theorem piece382 : checked node950 7 (some (2,![(3,27),(0,21),(9,38),(33,38)])) ![(1,31),(0,25),(18,18),(23,38)] := endPiece (transfer piece381 (by decide) (by decide))

private theorem piece383 : checked node951 8 none ![(5,25),(0,17),(13,37),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece360 (by decide) (by decide)
  · exact transfer piece361 (by decide) (by decide)
  · exact transfer piece382 (by decide) (by decide)
  · trivial

private theorem piece384 : checked node952 8 (some (0,![(7,23),(0,15),(15,35),(9,38)])) ![(5,25),(0,17),(13,37),(38,38)] := endPiece (transfer piece383 (by decide) (by decide))

private theorem piece385 : checked node953 9 none ![(11,19),(0,9),(20,29),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece384 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece386 : checked node451 8 (some (0,![(7,19),(0,9),(25,38),(9,35)])) ![(14,14),(0,11),(23,38),(5,38)] := by decide

private theorem piece387 : checked node487 8 (some (0,![(7,19),(0,9),(25,38),(9,35)])) ![(5,21),(0,11),(23,38),(14,14)] := endPiece (transfer piece155 (by decide) (by decide))

private theorem piece388 : checked node488 9 none ![(11,15),(0,4),(30,38),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece386 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece387 (by decide) (by decide)

private theorem piece389 : checked node565 8 none ![(11,25),(8,8),(23,38),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece178 (by decide) (by decide)

private theorem piece390 : checked node566 8 (some (0,![(13,23),(0,9),(25,38),(9,35)])) ![(11,25),(8,8),(23,38),(5,38)] := endPiece (transfer piece389 (by decide) (by decide))

private theorem piece391 : checked node588 8 none ![(13,23),(0,9),(25,38),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece196 (by decide) (by decide)
  · trivial

private theorem piece392 : checked node589 8 (some (0,![(13,23),(0,9),(25,38),(9,35)])) ![(11,25),(0,11),(23,38),(8,8)] := midPiece (transfer piece391 (by decide) (by decide))

private theorem piece393 : checked node590 9 none ![(16,19),(0,4),(30,38),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece390 (by decide) (by decide)
  · trivial
  · exact transfer piece392 (by decide) (by decide)

private theorem piece394 : checked node591 9 none ![(11,19),(0,4),(30,38),(20,24)] := splitPiece (transfer piece388 (by decide) (by decide)) (transfer piece393 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece395 : checked node451 8 (some (0,![(7,19),(0,9),(25,38),(13,38)])) ![(14,14),(0,11),(23,38),(9,38)] := by decide

private theorem piece396 : checked node487 8 (some (0,![(7,19),(0,9),(25,38),(13,38)])) ![(5,21),(0,11),(23,38),(14,14)] := endPiece (transfer piece155 (by decide) (by decide))

private theorem piece397 : checked node488 9 none ![(11,15),(0,4),(30,38),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece395 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece396 (by decide) (by decide)

private theorem piece398 : checked node565 8 none ![(11,25),(8,8),(23,38),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece178 (by decide) (by decide)

private theorem piece399 : checked node566 8 (some (0,![(13,23),(0,9),(25,38),(13,38)])) ![(11,25),(8,8),(23,38),(9,38)] := endPiece (transfer piece398 (by decide) (by decide))

private theorem piece400 : checked node954 9 none ![(16,19),(0,4),(30,38),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece399 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece401 : checked node955 9 none ![(11,19),(0,4),(30,38),(25,29)] := splitPiece (transfer piece397 (by decide) (by decide)) (transfer piece400 (by decide) (by decide))

private theorem piece402 : checked node956 9 none ![(11,19),(0,4),(30,38),(20,29)] := splitPiece (transfer piece394 (by decide) (by decide)) (transfer piece401 (by decide) (by decide))

private theorem piece403 : checked node618 8 none ![(14,14),(0,17),(23,38),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece219 (by decide) (by decide)
  · trivial
  · exact transfer piece233 (by decide) (by decide)

private theorem piece404 : checked node619 8 (some (4,![(9,17),(3,11),(29,38),(17,27)])) ![(14,14),(0,17),(23,38),(5,38)] := endPiece (transfer piece403 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece405 : checked node95 8 (some (4,![(9,17),(3,11),(29,38),(17,27)])) ![(5,21),(14,14),(23,38),(5,38)] := by decide

private theorem piece406 : checked node431 8 (some (4,![(9,17),(3,11),(29,38),(17,27)])) ![(5,21),(0,17),(23,38),(14,14)] := endPiece (transfer piece247 (by decide) (by decide))

private theorem piece407 : checked node957 9 none ![(11,15),(5,9),(30,38),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece404 (by decide) (by decide)
  · exact transfer piece405 (by decide) (by decide)
  · trivial
  · exact transfer piece406 (by decide) (by decide)

private theorem piece408 : checked node566 8 (some (0,![(13,23),(0,15),(25,38),(9,35)])) ![(11,25),(8,8),(23,38),(5,38)] := endPiece (transfer piece389 (by decide) (by decide))

private theorem piece409 : checked node430 8 none ![(13,23),(0,15),(25,38),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece257 (by decide) (by decide)
  · trivial

private theorem piece410 : checked node623 8 (some (0,![(13,23),(0,15),(25,38),(9,35)])) ![(11,25),(0,17),(23,38),(8,8)] := midPiece (transfer piece409 (by decide) (by decide))

private theorem piece411 : checked node624 9 none ![(16,19),(5,9),(30,38),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece408 (by decide) (by decide)
  · trivial
  · exact transfer piece410 (by decide) (by decide)

private theorem piece412 : checked node958 9 none ![(11,19),(5,9),(30,38),(20,24)] := splitPiece (transfer piece407 (by decide) (by decide)) (transfer piece411 (by decide) (by decide))

private theorem piece413 : checked node618 8 none ![(14,14),(0,17),(23,38),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece219 (by decide) (by decide)
  · trivial
  · exact transfer piece233 (by decide) (by decide)

private theorem piece414 : checked node619 8 (some (1,![(7,19),(1,13),(27,38),(17,37)])) ![(14,14),(0,17),(23,38),(9,38)] := endPiece (transfer piece413 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece415 : checked node95 8 (some (1,![(7,19),(1,13),(27,38),(17,37)])) ![(5,21),(14,14),(23,38),(9,38)] := by decide

private theorem piece416 : checked node431 8 (some (1,![(7,19),(1,13),(27,38),(17,37)])) ![(5,21),(0,17),(23,38),(14,14)] := endPiece (transfer piece247 (by decide) (by decide))

private theorem piece417 : checked node959 9 none ![(11,15),(5,9),(30,38),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece414 (by decide) (by decide)
  · exact transfer piece415 (by decide) (by decide)
  · trivial
  · exact transfer piece416 (by decide) (by decide)

private theorem piece418 : checked node566 8 (some (0,![(13,23),(0,15),(25,38),(13,38)])) ![(11,25),(8,8),(23,38),(9,38)] := endPiece (transfer piece398 (by decide) (by decide))

private theorem piece419 : checked node954 9 none ![(16,19),(5,9),(30,38),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece418 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece420 : checked node960 9 none ![(11,19),(5,9),(30,38),(25,29)] := splitPiece (transfer piece417 (by decide) (by decide)) (transfer piece419 (by decide) (by decide))

private theorem piece421 : checked node961 9 none ![(11,19),(5,9),(30,38),(20,29)] := splitPiece (transfer piece412 (by decide) (by decide)) (transfer piece420 (by decide) (by decide))

private theorem piece422 : checked node962 9 none ![(11,19),(0,9),(30,38),(20,29)] := splitPiece (transfer piece402 (by decide) (by decide)) (transfer piece421 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece423 : checked node448 7 (some (0,![(11,17),(0,23),(17,38),(3,38)])) ![(9,19),(8,8),(15,38),(0,38)] := by decide

private theorem piece424 : checked node617 7 (some (0,![(11,17),(0,23),(17,38),(3,38)])) ![(9,19),(0,25),(15,38),(8,8)] := endPiece (transfer piece232 (by decide) (by decide))

private theorem piece425 : checked node618 8 none ![(14,14),(0,17),(23,38),(15,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece423 (by decide) (by decide)
  · trivial
  · exact transfer piece424 (by decide) (by decide)

private theorem piece426 : checked node619 8 (some (0,![(7,23),(0,15),(25,38),(19,38)])) ![(14,14),(0,17),(23,38),(15,38)] := endPiece (transfer piece425 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece427 : checked node95 8 (some (0,![(7,23),(0,15),(25,38),(19,38)])) ![(5,25),(14,14),(23,38),(15,38)] := by decide

private theorem piece428 : checked node963 9 none ![(11,19),(0,9),(30,38),(30,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece426 (by decide) (by decide)
  · exact transfer piece427 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece429 : checked node964 9 none ![(11,19),(0,9),(30,38),(20,38)] := splitPiece (transfer piece422 (by decide) (by decide)) (transfer piece428 (by decide) (by decide))

private theorem piece430 : checked node965 9 none ![(11,19),(0,9),(20,38),(20,38)] := splitPiece (transfer piece385 (by decide) (by decide)) (transfer piece429 (by decide) (by decide))

private theorem piece431 : checked node966 9 none ![(1,19),(0,9),(20,38),(20,38)] := splitPiece (transfer piece324 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece432 : checked node2 9 none ![(1,19),(10,19),(20,38),(20,38)] := by decide

private theorem piece433 : checked node967 9 none ![(1,19),(0,19),(20,38),(20,38)] := splitPiece (transfer piece431 (by decide) (by decide)) (transfer piece432 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece434 : checked node656 7 (some (4,![(23,25),(0,29),(11,38),(1,38)])) ![(19,29),(30,30),(5,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece435 : checked node667 7 (some (4,![(23,25),(0,29),(11,38),(1,38)])) ![(19,29),(0,35),(30,30),(0,38)] := by decide

private theorem piece436 : checked node713 7 (some (4,![(23,25),(0,29),(11,38),(1,38)])) ![(19,29),(0,35),(5,38),(30,30)] := endPiece (transfer piece293 (by decide) (by decide))

private theorem piece437 : checked node714 8 none ![(24,24),(0,27),(13,38),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece434 (by decide) (by decide)
  · exact transfer piece435 (by decide) (by decide)
  · exact transfer piece436 (by decide) (by decide)

private theorem piece438 : checked node715 8 (some (4,![(19,37),(0,21),(19,38),(17,38)])) ![(24,24),(0,27),(13,38),(5,38)] := endPiece (transfer piece437 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece439 : checked node95 8 (some (4,![(19,37),(0,21),(19,38),(17,38)])) ![(15,37),(24,24),(13,38),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece440 : checked node981 8 (some (4,![(19,37),(0,21),(19,38),(17,38)])) ![(15,37),(0,27),(24,24),(5,38)] := by decide

private theorem piece441 : checked node803 8 (some (4,![(19,37),(0,21),(19,38),(17,38)])) ![(15,37),(0,27),(13,38),(24,24)] := endPiece (transfer piece315 (by decide) (by decide))

private theorem piece442 : checked node982 9 none ![(20,37),(0,19),(20,38),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece438 (by decide) (by decide)
  · exact transfer piece439 (by decide) (by decide)
  · exact transfer piece440 (by decide) (by decide)
  · exact transfer piece441 (by decide) (by decide)

private theorem piece443 : checked node983 9 none ![(1,37),(0,19),(20,38),(20,38)] := splitPiece (transfer piece433 (by decide) (by decide)) (transfer piece442 (by decide) (by decide))

private theorem piece444 : checked node984 9 none ![(1,37),(0,19),(20,38),(0,38)] := splitPiece (transfer piece318 (by decide) (by decide)) (transfer piece443 (by decide) (by decide))

private theorem piece445 : checked node985 9 none ![(1,37),(0,19),(0,38),(0,38)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece444 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece446 : checked node890 9 none ![(1,19),(20,38),(0,9),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece447 : checked node988 7 (some (2,![(13,15),(9,38),(0,21),(0,38)])) ![(9,19),(8,8),(0,25),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece448 : checked node994 7 (some (2,![(13,15),(9,38),(0,21),(0,38)])) ![(9,19),(5,38),(8,8),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece449 : checked node26 7 none ![(9,19),(5,21),(0,25),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece450 : checked node890 7 none ![(9,19),(22,38),(0,12),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece451 : checked node1 7 none ![(9,19),(22,30),(13,25),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece452 : checked node995 7 none ![(9,19),(31,38),(13,19),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece453 : checked node1014 6 (some (0,![(5,23),(25,38),(15,31),(0,19)])) ![(16,16),(23,38),(13,33),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece454 : checked node1025 6 (some (0,![(5,23),(25,38),(15,31),(0,19)])) ![(3,25),(23,38),(16,16),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece455 : checked node34 6 (some (0,![(5,23),(25,38),(15,31),(0,19)])) ![(3,25),(23,38),(13,33),(16,16)] := by decide

private theorem piece456 : checked node1026 7 none ![(9,19),(31,38),(20,25),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece453 (by decide) (by decide)
  · trivial
  · exact transfer piece454 (by decide) (by decide)
  · exact transfer piece455 (by decide) (by decide)

private theorem piece457 : checked node1027 7 none ![(9,19),(31,38),(13,25),(8,8)] := splitPiece (transfer piece452 (by decide) (by decide)) (transfer piece456 (by decide) (by decide))

private theorem piece458 : checked node1028 7 none ![(9,19),(22,38),(13,25),(8,8)] := splitPiece (transfer piece451 (by decide) (by decide)) (transfer piece457 (by decide) (by decide))

private theorem piece459 : checked node1029 7 none ![(9,19),(22,38),(0,25),(8,8)] := splitPiece (transfer piece450 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

private theorem piece460 : checked node1030 7 none ![(9,19),(5,38),(0,25),(8,8)] := splitPiece (transfer piece449 (by decide) (by decide)) (transfer piece459 (by decide) (by decide))

private theorem piece461 : checked node1031 7 (some (2,![(13,15),(9,38),(0,21),(0,38)])) ![(9,19),(5,38),(0,25),(8,8)] := endPiece (transfer piece460 (by decide) (by decide))

private theorem piece462 : checked node1032 8 none ![(14,14),(13,38),(0,17),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece447 (by decide) (by decide)
  · exact transfer piece448 (by decide) (by decide)
  · exact transfer piece461 (by decide) (by decide)

private theorem piece463 : checked node1033 8 (some (0,![(1,13),(15,38),(0,15),(0,31)])) ![(14,14),(13,38),(0,17),(0,35)] := endPiece (transfer piece462 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece464 : checked node264 8 (some (0,![(1,13),(15,38),(0,15),(0,31)])) ![(1,15),(14,14),(0,17),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece465 : checked node1035 8 (some (0,![(1,13),(15,38),(0,15),(0,31)])) ![(1,15),(13,38),(14,14),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece466 : checked node187 5 (some (2,![(1,29),(19,38),(0,37),(33,38)])) ![(18,18),(15,38),(0,38),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece467 : checked node1037 4 (some (3,![(1,37),(13,23),(0,25),(11,38)])) ![(16,16),(11,25),(0,27),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece468 : checked node1060 4 (some (3,![(1,37),(13,23),(0,25),(11,38)])) ![(1,37),(16,16),(0,27),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece469 : checked node391 4 (some (3,![(1,37),(13,23),(0,25),(11,38)])) ![(1,37),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece470 : checked node15 4 (some (3,![(1,37),(13,23),(0,25),(11,38)])) ![(1,37),(11,25),(0,27),(16,16)] := by decide

private theorem piece471 : checked node1061 5 none ![(1,33),(18,18),(0,19),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece467 (by decide) (by decide)
  · exact transfer piece468 (by decide) (by decide)
  · exact transfer piece469 (by decide) (by decide)
  · exact transfer piece470 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece472 : checked node2 5 none ![(1,33),(18,18),(20,38),(23,38)] := by decide

private theorem piece473 : checked node1062 5 none ![(1,33),(18,18),(0,38),(23,38)] := splitPiece (transfer piece471 (by decide) (by decide)) (transfer piece472 (by decide) (by decide))

private theorem piece474 : checked node1063 5 (some (2,![(1,29),(19,38),(0,37),(33,38)])) ![(1,33),(18,18),(0,38),(23,38)] := endPiece (transfer piece473 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece475 : checked node34 5 (some (2,![(1,29),(19,38),(0,37),(33,38)])) ![(1,33),(15,38),(18,18),(23,38)] := by decide

private theorem piece476 : checked node1064 6 none ![(1,27),(23,37),(0,33),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece466 (by decide) (by decide)
  · exact transfer piece474 (by decide) (by decide)
  · exact transfer piece475 (by decide) (by decide)
  · trivial

private theorem piece477 : checked node1065 6 (some (0,![(1,25),(25,35),(0,31),(0,38)])) ![(1,27),(23,37),(0,33),(38,38)] := endPiece (transfer piece476 (by decide) (by decide))

private theorem piece478 : checked node1066 7 none ![(1,21),(30,30),(0,25),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece477 (by decide) (by decide)

private theorem piece479 : checked node1067 7 (some (0,![(1,19),(7,38),(0,23),(3,25)])) ![(1,21),(30,30),(0,25),(0,29)] := endPiece (transfer piece478 (by decide) (by decide))

private theorem piece480 : checked node1068 8 none ![(1,15),(13,38),(0,17),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece479 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece481 : checked node1069 8 (some (0,![(1,13),(15,38),(0,15),(0,31)])) ![(1,15),(13,38),(0,17),(14,14)] := endPiece (transfer piece480 (by decide) (by decide))

private theorem piece482 : checked node1070 9 none ![(1,10),(20,38),(0,9),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece463 (by decide) (by decide)
  · exact transfer piece464 (by decide) (by decide)
  · exact transfer piece465 (by decide) (by decide)
  · exact transfer piece481 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece483 : checked node1 9 none ![(11,19),(20,29),(0,9),(10,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece484 : checked node187 6 (some (2,![(1,33),(19,38),(0,23),(33,38)])) ![(18,18),(15,38),(0,27),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece485 : checked node1071 5 (some (3,![(1,25),(13,23),(0,19),(11,38)])) ![(16,16),(11,25),(0,21),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece486 : checked node273 5 (some (3,![(1,25),(13,23),(0,19),(11,38)])) ![(1,25),(16,16),(0,21),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece487 : checked node434 5 (some (3,![(1,25),(13,23),(0,19),(11,38)])) ![(1,25),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece488 : checked node27 5 (some (3,![(1,25),(13,23),(0,19),(11,38)])) ![(1,25),(11,25),(0,21),(16,16)] := by decide

private theorem piece489 : checked node1072 6 none ![(1,19),(18,18),(0,13),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece485 (by decide) (by decide)
  · exact transfer piece486 (by decide) (by decide)
  · exact transfer piece487 (by decide) (by decide)
  · exact transfer piece488 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece490 : checked node2 6 none ![(1,19),(18,18),(14,27),(23,38)] := by decide

private theorem piece491 : checked node1073 6 none ![(1,19),(18,18),(0,27),(23,38)] := splitPiece (transfer piece489 (by decide) (by decide)) (transfer piece490 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece492 : checked node1076 6 none ![(20,37),(18,18),(0,27),(23,38)] := by decide

private theorem piece493 : checked node1077 6 none ![(1,37),(18,18),(0,27),(23,38)] := splitPiece (transfer piece491 (by decide) (by decide)) (transfer piece492 (by decide) (by decide))

private theorem piece494 : checked node1078 6 (some (2,![(1,33),(19,38),(0,23),(33,38)])) ![(1,37),(18,18),(0,27),(23,38)] := endPiece (transfer piece493 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece495 : checked node34 6 (some (2,![(1,33),(19,38),(0,23),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece496 : checked node1079 7 none ![(1,31),(23,37),(0,19),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece484 (by decide) (by decide)
  · exact transfer piece494 (by decide) (by decide)
  · exact transfer piece495 (by decide) (by decide)
  · trivial

private theorem piece497 : checked node1080 7 (some (0,![(1,29),(25,35),(0,17),(0,38)])) ![(1,31),(23,37),(0,19),(38,38)] := endPiece (transfer piece496 (by decide) (by decide))

private theorem piece498 : checked node1081 8 none ![(5,25),(30,30),(0,11),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece497 (by decide) (by decide)

private theorem piece499 : checked node1082 8 (some (0,![(7,23),(25,38),(0,9),(0,25)])) ![(5,25),(30,30),(0,11),(0,29)] := endPiece (transfer piece498 (by decide) (by decide))

private theorem piece500 : checked node1083 9 none ![(11,19),(30,38),(0,4),(10,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece499 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece501 : checked node1087 8 (some (0,![(7,19),(25,38),(0,9),(3,31)])) ![(14,14),(23,38),(0,11),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece502 : checked node187 5 (some (2,![(1,35),(19,38),(0,31),(33,38)])) ![(18,18),(15,38),(0,35),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece503 : checked node1089 4 (some (3,![(1,25),(13,23),(0,23),(11,38)])) ![(16,16),(11,25),(0,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece504 : checked node1110 4 (some (3,![(1,25),(13,23),(0,23),(11,38)])) ![(1,25),(16,16),(0,25),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece505 : checked node434 4 (some (3,![(1,25),(13,23),(0,23),(11,38)])) ![(1,25),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece506 : checked node27 4 (some (3,![(1,25),(13,23),(0,23),(11,38)])) ![(1,25),(11,25),(0,25),(16,16)] := by decide

private theorem piece507 : checked node1111 5 none ![(1,19),(18,18),(0,17),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece503 (by decide) (by decide)
  · exact transfer piece504 (by decide) (by decide)
  · exact transfer piece505 (by decide) (by decide)
  · exact transfer piece506 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece508 : checked node2 5 none ![(1,19),(18,18),(18,35),(23,38)] := by decide

private theorem piece509 : checked node1112 5 none ![(1,19),(18,18),(0,35),(23,38)] := splitPiece (transfer piece507 (by decide) (by decide)) (transfer piece508 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece510 : checked node1114 5 none ![(20,37),(18,18),(0,35),(23,38)] := by decide

private theorem piece511 : checked node1115 5 none ![(1,37),(18,18),(0,35),(23,38)] := splitPiece (transfer piece509 (by decide) (by decide)) (transfer piece510 (by decide) (by decide))

private theorem piece512 : checked node1116 5 (some (2,![(1,35),(19,38),(0,31),(33,38)])) ![(1,37),(18,18),(0,35),(23,38)] := endPiece (transfer piece511 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece513 : checked node34 5 (some (2,![(1,35),(19,38),(0,31),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece514 : checked node1117 6 none ![(1,33),(23,37),(0,27),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece502 (by decide) (by decide)
  · exact transfer piece512 (by decide) (by decide)
  · exact transfer piece513 (by decide) (by decide)
  · trivial

private theorem piece515 : checked node1118 6 (some (0,![(1,31),(25,35),(0,25),(0,38)])) ![(1,33),(23,37),(0,27),(38,38)] := endPiece (transfer piece514 (by decide) (by decide))

private theorem piece516 : checked node1119 7 none ![(1,27),(30,30),(0,19),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece515 (by decide) (by decide)

private theorem piece517 : checked node1120 7 (some (0,![(1,25),(17,38),(0,17),(3,25)])) ![(1,27),(30,30),(0,19),(0,29)] := endPiece (transfer piece516 (by decide) (by decide))

private theorem piece518 : checked node1121 8 none ![(5,21),(23,38),(0,11),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece517 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece519 : checked node1122 8 (some (0,![(7,19),(25,38),(0,9),(3,31)])) ![(5,21),(23,38),(0,11),(14,14)] := endPiece (transfer piece518 (by decide) (by decide))

private theorem piece520 : checked node1123 9 none ![(11,15),(30,38),(0,4),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece501 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece519 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece521 : checked node401 6 (some (2,![(3,33),(11,38),(0,19),(0,5)])) ![(20,20),(7,38),(0,23),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece522 : checked node15 6 (some (2,![(3,33),(11,38),(0,19),(0,5)])) ![(1,37),(20,20),(0,23),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece523 : checked node1126 6 none ![(1,19),(7,38),(20,20),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece524 : checked node0 5 none ![(22,22),(0,19),(13,27),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece525 : checked node1128 5 none ![(22,22),(0,9),(13,27),(16,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece526 : checked node1130 5 none ![(22,22),(0,9),(13,27),(24,31)] := by decide

private theorem piece527 : checked node1131 5 none ![(22,22),(0,9),(13,27),(16,31)] := splitPiece (transfer piece525 (by decide) (by decide)) (transfer piece526 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece528 : checked node2 5 none ![(22,22),(10,19),(13,27),(16,31)] := by decide

private theorem piece529 : checked node1132 5 none ![(22,22),(0,19),(13,27),(16,31)] := splitPiece (transfer piece527 (by decide) (by decide)) (transfer piece528 (by decide) (by decide))

private theorem piece530 : checked node1133 5 none ![(22,22),(0,19),(13,27),(0,31)] := splitPiece (transfer piece524 (by decide) (by decide)) (transfer piece529 (by decide) (by decide))

private theorem piece531 : checked node1134 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(22,22),(0,19),(13,27),(0,31)] := endPiece (transfer piece530 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece532 : checked node1157 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(22,22),(20,38),(13,27),(0,31)] := by decide

private theorem piece533 : checked node1158 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(22,22),(0,38),(13,27),(0,31)] := splitPiece (transfer piece531 (by decide) (by decide)) (transfer piece532 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece534 : checked node557 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(15,37),(22,22),(13,27),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece535 : checked node1161 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(15,37),(0,38),(22,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece536 : checked node1162 5 (some (3,![(15,37),(1,38),(15,25),(0,27)])) ![(15,37),(0,38),(13,27),(22,22)] := by decide

private theorem piece537 : checked node1163 6 none ![(20,37),(7,38),(20,20),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece533 (by decide) (by decide)
  · exact transfer piece534 (by decide) (by decide)
  · exact transfer piece535 (by decide) (by decide)
  · exact transfer piece536 (by decide) (by decide)

private theorem piece538 : checked node1164 6 none ![(1,37),(7,38),(20,20),(0,15)] := splitPiece (transfer piece523 (by decide) (by decide)) (transfer piece537 (by decide) (by decide))

private theorem piece539 : checked node1165 6 (some (2,![(3,33),(11,38),(0,19),(0,5)])) ![(1,37),(7,38),(20,20),(0,15)] := endPiece (transfer piece538 (by decide) (by decide))

private theorem piece540 : checked node1166 7 none ![(5,31),(15,38),(1,15),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece521 (by decide) (by decide)
  · exact transfer piece522 (by decide) (by decide)
  · exact transfer piece539 (by decide) (by decide)
  · trivial

private theorem piece541 : checked node1167 7 (some (0,![(7,29),(17,38),(3,13),(0,38)])) ![(5,31),(15,38),(1,15),(0,0)] := endPiece (transfer piece540 (by decide) (by decide))

private theorem piece542 : checked node1168 8 none ![(11,25),(23,38),(8,8),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece541 (by decide) (by decide)

private theorem piece543 : checked node1169 8 (some (0,![(13,23),(25,38),(0,9),(3,31)])) ![(11,25),(23,38),(8,8),(0,35)] := endPiece (transfer piece542 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece544 : checked node187 5 (some (2,![(1,37),(19,38),(0,29),(33,38)])) ![(18,18),(15,38),(0,33),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece545 : checked node1171 4 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(16,16),(11,25),(0,23),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece546 : checked node1179 4 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(16,16),(0,23),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece547 : checked node434 4 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece548 : checked node27 4 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(11,25),(0,23),(16,16)] := by decide

private theorem piece549 : checked node1180 5 none ![(1,19),(18,18),(0,16),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece545 (by decide) (by decide)
  · exact transfer piece546 (by decide) (by decide)
  · exact transfer piece547 (by decide) (by decide)
  · exact transfer piece548 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece550 : checked node2 5 none ![(1,19),(18,18),(17,33),(23,38)] := by decide

private theorem piece551 : checked node1181 5 none ![(1,19),(18,18),(0,33),(23,38)] := splitPiece (transfer piece549 (by decide) (by decide)) (transfer piece550 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece552 : checked node1184 5 none ![(20,37),(18,18),(0,33),(23,38)] := by decide

private theorem piece553 : checked node1185 5 none ![(1,37),(18,18),(0,33),(23,38)] := splitPiece (transfer piece551 (by decide) (by decide)) (transfer piece552 (by decide) (by decide))

private theorem piece554 : checked node1186 5 (some (2,![(1,37),(19,38),(0,29),(33,38)])) ![(1,37),(18,18),(0,33),(23,38)] := endPiece (transfer piece553 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece555 : checked node34 5 (some (2,![(1,37),(19,38),(0,29),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece556 : checked node1187 6 none ![(1,35),(23,37),(0,25),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece544 (by decide) (by decide)
  · exact transfer piece554 (by decide) (by decide)
  · exact transfer piece555 (by decide) (by decide)
  · trivial

private theorem piece557 : checked node1188 6 (some (0,![(3,33),(25,35),(0,23),(0,38)])) ![(1,35),(23,37),(0,25),(38,38)] := endPiece (transfer piece556 (by decide) (by decide))

private theorem piece558 : checked node1189 7 none ![(7,29),(30,30),(0,17),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece557 (by decide) (by decide)

private theorem piece559 : checked node1190 7 (some (0,![(9,27),(19,38),(0,15),(0,25)])) ![(7,29),(30,30),(0,17),(0,29)] := endPiece (transfer piece558 (by decide) (by decide))

private theorem piece560 : checked node1191 8 none ![(13,23),(25,38),(0,9),(3,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece559 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece561 : checked node1192 8 (some (0,![(13,23),(25,38),(0,9),(3,31)])) ![(11,25),(23,38),(0,11),(8,8)] := midPiece (transfer piece560 (by decide) (by decide))

private theorem piece562 : checked node1193 9 none ![(16,19),(30,38),(0,4),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece543 (by decide) (by decide)
  · exact transfer piece561 (by decide) (by decide)

private theorem piece563 : checked node1194 9 none ![(11,19),(30,38),(0,4),(15,19)] := splitPiece (transfer piece520 (by decide) (by decide)) (transfer piece562 (by decide) (by decide))

private theorem piece564 : checked node1195 9 none ![(11,19),(30,38),(0,4),(10,19)] := splitPiece (transfer piece500 (by decide) (by decide)) (transfer piece563 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece565 : checked node187 6 (some (2,![(1,33),(19,38),(0,29),(33,38)])) ![(18,18),(15,38),(0,33),(23,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece566 : checked node1171 5 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(16,16),(11,25),(0,23),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece567 : checked node1179 5 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(16,16),(0,23),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece568 : checked node434 5 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece569 : checked node27 5 (some (3,![(1,25),(13,23),(0,21),(11,38)])) ![(1,25),(11,25),(0,23),(16,16)] := by decide

private theorem piece570 : checked node1180 6 none ![(1,19),(18,18),(0,16),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece566 (by decide) (by decide)
  · exact transfer piece567 (by decide) (by decide)
  · exact transfer piece568 (by decide) (by decide)
  · exact transfer piece569 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece571 : checked node2 6 none ![(1,19),(18,18),(17,33),(23,38)] := by decide

private theorem piece572 : checked node1181 6 none ![(1,19),(18,18),(0,33),(23,38)] := splitPiece (transfer piece570 (by decide) (by decide)) (transfer piece571 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece573 : checked node1184 6 none ![(20,37),(18,18),(0,33),(23,38)] := by decide

private theorem piece574 : checked node1185 6 none ![(1,37),(18,18),(0,33),(23,38)] := splitPiece (transfer piece572 (by decide) (by decide)) (transfer piece573 (by decide) (by decide))

private theorem piece575 : checked node1186 6 (some (2,![(1,33),(19,38),(0,29),(33,38)])) ![(1,37),(18,18),(0,33),(23,38)] := endPiece (transfer piece574 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece576 : checked node34 6 (some (2,![(1,33),(19,38),(0,29),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece577 : checked node1187 7 none ![(1,31),(23,37),(0,25),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece565 (by decide) (by decide)
  · exact transfer piece575 (by decide) (by decide)
  · exact transfer piece576 (by decide) (by decide)
  · trivial

private theorem piece578 : checked node1188 7 (some (0,![(1,29),(25,35),(0,23),(0,38)])) ![(1,31),(23,37),(0,25),(38,38)] := endPiece (transfer piece577 (by decide) (by decide))

private theorem piece579 : checked node1189 8 none ![(5,25),(30,30),(0,17),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece578 (by decide) (by decide)

private theorem piece580 : checked node1190 8 (some (0,![(7,23),(25,38),(0,15),(0,25)])) ![(5,25),(30,30),(0,17),(0,29)] := endPiece (transfer piece579 (by decide) (by decide))

private theorem piece581 : checked node1191 9 none ![(11,19),(30,38),(5,9),(10,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece580 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece582 : checked node1084 7 (some (0,![(11,17),(17,38),(0,23),(0,38)])) ![(9,19),(15,38),(8,8),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece583 : checked node890 7 none ![(9,19),(15,38),(0,12),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece584 : checked node26 7 none ![(9,19),(15,26),(13,25),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece585 : checked node995 7 none ![(9,19),(27,38),(13,19),(8,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece586 : checked node1207 6 none ![(16,16),(19,38),(13,33),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece587 : checked node1212 6 none ![(16,16),(19,38),(13,33),(12,23)] := by decide

private theorem piece588 : checked node1213 6 none ![(16,16),(19,38),(13,33),(0,23)] := splitPiece (transfer piece586 (by decide) (by decide)) (transfer piece587 (by decide) (by decide))

private theorem piece589 : checked node1214 6 (some (0,![(5,23),(21,38),(15,31),(0,19)])) ![(16,16),(19,38),(13,33),(0,23)] := endPiece (transfer piece588 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece590 : checked node1025 6 (some (0,![(5,23),(21,38),(15,31),(0,19)])) ![(3,25),(19,38),(16,16),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece591 : checked node34 6 (some (0,![(5,23),(21,38),(15,31),(0,19)])) ![(3,25),(19,38),(13,33),(16,16)] := by decide

private theorem piece592 : checked node1215 7 none ![(9,19),(27,38),(20,25),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece589 (by decide) (by decide)
  · trivial
  · exact transfer piece590 (by decide) (by decide)
  · exact transfer piece591 (by decide) (by decide)

private theorem piece593 : checked node1216 7 none ![(9,19),(27,38),(13,25),(8,8)] := splitPiece (transfer piece585 (by decide) (by decide)) (transfer piece592 (by decide) (by decide))

private theorem piece594 : checked node1217 7 none ![(9,19),(15,38),(13,25),(8,8)] := splitPiece (transfer piece584 (by decide) (by decide)) (transfer piece593 (by decide) (by decide))

private theorem piece595 : checked node1218 7 none ![(9,19),(15,38),(0,25),(8,8)] := splitPiece (transfer piece583 (by decide) (by decide)) (transfer piece594 (by decide) (by decide))

private theorem piece596 : checked node1219 7 (some (0,![(11,17),(17,38),(0,23),(0,38)])) ![(9,19),(15,38),(0,25),(8,8)] := endPiece (transfer piece595 (by decide) (by decide))

private theorem piece597 : checked node1220 8 none ![(14,14),(23,38),(0,17),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece582 (by decide) (by decide)
  · exact transfer piece596 (by decide) (by decide)

private theorem piece598 : checked node1221 8 (some (0,![(7,19),(25,38),(0,15),(3,31)])) ![(14,14),(23,38),(0,17),(0,35)] := endPiece (transfer piece597 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece599 : checked node1223 8 (some (0,![(7,19),(25,38),(0,15),(3,31)])) ![(5,21),(23,38),(14,14),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece600 : checked node187 5 (some (2,![(1,35),(19,38),(0,37),(33,38)])) ![(18,18),(15,38),(0,38),(23,38)] := by decide

private theorem piece601 : checked node1061 5 none ![(1,37),(18,18),(0,19),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece467 (by decide) (by decide)
  · exact transfer piece468 (by decide) (by decide)
  · exact transfer piece469 (by decide) (by decide)
  · exact transfer piece470 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece602 : checked node2 5 none ![(1,37),(18,18),(20,38),(23,38)] := by decide

private theorem piece603 : checked node1062 5 none ![(1,37),(18,18),(0,38),(23,38)] := splitPiece (transfer piece601 (by decide) (by decide)) (transfer piece602 (by decide) (by decide))

private theorem piece604 : checked node1063 5 (some (2,![(1,35),(19,38),(0,37),(33,38)])) ![(1,37),(18,18),(0,38),(23,38)] := endPiece (transfer piece603 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece605 : checked node34 5 (some (2,![(1,35),(19,38),(0,37),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece606 : checked node1064 6 none ![(1,33),(23,37),(0,33),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece600 (by decide) (by decide)
  · exact transfer piece604 (by decide) (by decide)
  · exact transfer piece605 (by decide) (by decide)
  · trivial

private theorem piece607 : checked node1065 6 (some (0,![(1,31),(25,35),(0,31),(0,38)])) ![(1,33),(23,37),(0,33),(38,38)] := endPiece (transfer piece606 (by decide) (by decide))

private theorem piece608 : checked node1066 7 none ![(1,27),(30,30),(0,25),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece607 (by decide) (by decide)

private theorem piece609 : checked node1067 7 (some (0,![(1,25),(17,38),(0,23),(3,25)])) ![(1,27),(30,30),(0,25),(0,29)] := endPiece (transfer piece608 (by decide) (by decide))

private theorem piece610 : checked node1068 8 none ![(5,21),(23,38),(0,17),(14,14)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece609 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece611 : checked node1069 8 (some (0,![(7,19),(25,38),(0,15),(3,31)])) ![(5,21),(23,38),(0,17),(14,14)] := endPiece (transfer piece610 (by decide) (by decide))

private theorem piece612 : checked node1224 9 none ![(11,15),(30,38),(5,9),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece598 (by decide) (by decide)
  · trivial
  · exact transfer piece599 (by decide) (by decide)
  · exact transfer piece611 (by decide) (by decide)

private theorem piece613 : checked node1169 8 (some (0,![(13,23),(25,38),(0,15),(3,31)])) ![(11,25),(23,38),(8,8),(0,35)] := endPiece (transfer piece542 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece614 : checked node187 5 (some (2,![(1,37),(19,38),(0,35),(33,38)])) ![(18,18),(15,38),(0,38),(23,38)] := by decide

private theorem piece615 : checked node1063 5 (some (2,![(1,37),(19,38),(0,35),(33,38)])) ![(1,37),(18,18),(0,38),(23,38)] := endPiece (transfer piece603 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece616 : checked node34 5 (some (2,![(1,37),(19,38),(0,35),(33,38)])) ![(1,37),(15,38),(18,18),(23,38)] := by decide

private theorem piece617 : checked node1064 6 none ![(1,35),(23,37),(0,31),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece614 (by decide) (by decide)
  · exact transfer piece615 (by decide) (by decide)
  · exact transfer piece616 (by decide) (by decide)
  · trivial

private theorem piece618 : checked node1065 6 (some (0,![(3,33),(25,35),(0,29),(0,38)])) ![(1,35),(23,37),(0,31),(38,38)] := endPiece (transfer piece617 (by decide) (by decide))

private theorem piece619 : checked node1066 7 none ![(7,29),(30,30),(0,23),(0,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece618 (by decide) (by decide)

private theorem piece620 : checked node1067 7 (some (0,![(9,27),(19,38),(0,21),(0,25)])) ![(7,29),(30,30),(0,23),(0,29)] := endPiece (transfer piece619 (by decide) (by decide))

private theorem piece621 : checked node1068 8 none ![(13,23),(25,38),(0,15),(3,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece620 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece622 : checked node1225 8 (some (0,![(13,23),(25,38),(0,15),(3,31)])) ![(11,25),(23,38),(0,17),(8,8)] := midPiece (transfer piece621 (by decide) (by decide))

private theorem piece623 : checked node1226 9 none ![(16,19),(30,38),(5,9),(15,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece613 (by decide) (by decide)
  · exact transfer piece622 (by decide) (by decide)

private theorem piece624 : checked node1227 9 none ![(11,19),(30,38),(5,9),(15,19)] := splitPiece (transfer piece612 (by decide) (by decide)) (transfer piece623 (by decide) (by decide))

private theorem piece625 : checked node1228 9 none ![(11,19),(30,38),(5,9),(10,19)] := splitPiece (transfer piece581 (by decide) (by decide)) (transfer piece624 (by decide) (by decide))

private theorem piece626 : checked node1229 9 none ![(11,19),(30,38),(0,9),(10,19)] := splitPiece (transfer piece564 (by decide) (by decide)) (transfer piece625 (by decide) (by decide))

private theorem piece627 : checked node1230 9 none ![(11,19),(20,38),(0,9),(10,19)] := splitPiece (transfer piece483 (by decide) (by decide)) (transfer piece626 (by decide) (by decide))

private theorem piece628 : checked node1231 9 none ![(1,19),(20,38),(0,9),(10,19)] := splitPiece (transfer piece482 (by decide) (by decide)) (transfer piece627 (by decide) (by decide))

private theorem piece629 : checked node1232 9 none ![(1,19),(20,38),(0,9),(0,19)] := splitPiece (transfer piece446 (by decide) (by decide)) (transfer piece628 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece630 : checked node995 9 none ![(1,19),(20,38),(10,19),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece631 : checked node50 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,15),(13,25),(3,27),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece632 : checked node1234 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,15),(26,38),(3,15),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece633 : checked node1242 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,8),(26,38),(16,27),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece634 : checked node1242 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(9,15),(26,38),(16,27),(0,0)] := by decide

private theorem piece635 : checked node1243 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,15),(26,38),(16,27),(0,0)] := splitPiece (transfer piece633 (by decide) (by decide)) (transfer piece634 (by decide) (by decide))

private theorem piece636 : checked node1244 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,15),(26,38),(3,27),(0,0)] := splitPiece (transfer piece632 (by decide) (by decide)) (transfer piece635 (by decide) (by decide))

private theorem piece637 : checked node1245 8 (some (4,![(1,11),(19,38),(9,21),(7,23)])) ![(1,15),(13,38),(3,27),(0,0)] := splitPiece (transfer piece631 (by decide) (by decide)) (transfer piece636 (by decide) (by decide))

private theorem piece638 : checked node1246 9 none ![(1,10),(20,38),(10,19),(10,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece637 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece639 : checked node1249 9 none ![(11,19),(20,38),(10,19),(10,19)] := by decide

private theorem piece640 : checked node1250 9 none ![(1,19),(20,38),(10,19),(10,19)] := splitPiece (transfer piece638 (by decide) (by decide)) (transfer piece639 (by decide) (by decide))

private theorem piece641 : checked node1251 9 none ![(1,19),(20,38),(10,19),(0,19)] := splitPiece (transfer piece630 (by decide) (by decide)) (transfer piece640 (by decide) (by decide))

private theorem piece642 : checked node1252 9 none ![(1,19),(20,38),(0,19),(0,19)] := splitPiece (transfer piece629 (by decide) (by decide)) (transfer piece641 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece643 : checked node1262 7 (some (4,![(23,25),(11,38),(0,29),(0,38)])) ![(19,29),(30,30),(0,35),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece644 : checked node1265 7 (some (4,![(23,25),(11,38),(0,29),(0,38)])) ![(19,29),(5,38),(30,30),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece645 : checked node1274 6 none ![(22,22),(0,14),(0,25),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece646 : checked node1286 6 none ![(22,22),(15,29),(0,25),(15,38)] := by decide

private theorem piece647 : checked node1287 6 none ![(22,22),(0,29),(0,25),(15,38)] := splitPiece (transfer piece645 (by decide) (by decide)) (transfer piece646 (by decide) (by decide))

private theorem piece648 : checked node1288 6 (some (4,![(17,31),(3,23),(0,19),(27,33)])) ![(22,22),(0,29),(0,25),(15,38)] := endPiece (transfer piece647 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece649 : checked node1294 6 (some (4,![(17,31),(3,23),(0,19),(27,33)])) ![(13,35),(22,22),(0,25),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece650 : checked node1301 6 (some (4,![(17,31),(3,23),(0,19),(27,33)])) ![(13,35),(0,29),(22,22),(15,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece651 : checked node15 6 (some (4,![(17,31),(3,23),(0,19),(27,33)])) ![(13,35),(0,29),(0,25),(22,22)] := by decide

private theorem piece652 : checked node1302 7 none ![(19,29),(5,21),(0,17),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece648 (by decide) (by decide)
  · exact transfer piece649 (by decide) (by decide)
  · exact transfer piece650 (by decide) (by decide)
  · exact transfer piece651 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece653 : checked node222 7 none ![(19,29),(22,38),(0,17),(30,30)] := by decide

private theorem piece654 : checked node1303 7 none ![(19,29),(5,38),(0,17),(30,30)] := splitPiece (transfer piece652 (by decide) (by decide)) (transfer piece653 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece655 : checked node123 7 none ![(19,29),(5,38),(18,35),(30,30)] := by decide

private theorem piece656 : checked node1304 7 none ![(19,29),(5,38),(0,35),(30,30)] := splitPiece (transfer piece654 (by decide) (by decide)) (transfer piece655 (by decide) (by decide))

private theorem piece657 : checked node1305 7 (some (4,![(23,25),(11,38),(0,29),(0,38)])) ![(19,29),(5,38),(0,35),(30,30)] := endPiece (transfer piece656 (by decide) (by decide))

private theorem piece658 : checked node1306 8 none ![(24,24),(13,38),(0,27),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece643 (by decide) (by decide)
  · exact transfer piece644 (by decide) (by decide)
  · exact transfer piece657 (by decide) (by decide)

private theorem piece659 : checked node1307 8 (some (0,![(17,37),(15,38),(0,25),(0,31)])) ![(24,24),(13,38),(0,27),(0,35)] := endPiece (transfer piece658 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece660 : checked node1318 8 (some (0,![(17,37),(15,38),(0,25),(0,31)])) ![(15,37),(24,24),(0,27),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece661 : checked node1341 8 (some (0,![(17,37),(15,38),(0,25),(0,31)])) ![(15,37),(13,38),(24,24),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece662 : checked node1351 7 (some (1,![(11,37),(9,38),(0,31),(17,31)])) ![(9,37),(8,8),(0,35),(9,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece663 : checked node992 6 (some (0,![(5,37),(0,38),(3,13),(0,38)])) ![(3,37),(0,0),(1,15),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece664 : checked node401 5 (some (2,![(1,37),(0,38),(0,19),(0,5)])) ![(20,20),(0,38),(0,23),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece665 : checked node15 5 (some (2,![(1,37),(0,38),(0,19),(0,5)])) ![(1,37),(20,20),(0,23),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece666 : checked node1 5 none ![(1,37),(0,19),(20,20),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece667 : checked node1353 4 (some (3,![(1,37),(15,38),(15,25),(0,27)])) ![(22,22),(13,38),(13,27),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece668 : checked node782 4 (some (3,![(1,37),(15,38),(15,25),(0,27)])) ![(1,37),(22,22),(13,27),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece669 : checked node1377 4 (some (3,![(1,37),(15,38),(15,25),(0,27)])) ![(1,37),(13,38),(22,22),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece670 : checked node34 4 (some (3,![(1,37),(15,38),(15,25),(0,27)])) ![(1,37),(13,38),(13,27),(22,22)] := by decide

private theorem piece671 : checked node1378 5 none ![(1,37),(20,38),(20,20),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece667 (by decide) (by decide)
  · exact transfer piece668 (by decide) (by decide)
  · exact transfer piece669 (by decide) (by decide)
  · exact transfer piece670 (by decide) (by decide)

private theorem piece672 : checked node1379 5 none ![(1,37),(0,38),(20,20),(0,15)] := splitPiece (transfer piece666 (by decide) (by decide)) (transfer piece671 (by decide) (by decide))

private theorem piece673 : checked node1380 5 (some (2,![(1,37),(0,38),(0,19),(0,5)])) ![(1,37),(0,38),(20,20),(0,15)] := endPiece (transfer piece672 (by decide) (by decide))

private theorem piece674 : checked node1381 6 none ![(3,37),(0,38),(1,15),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece664 (by decide) (by decide)
  · exact transfer piece665 (by decide) (by decide)
  · exact transfer piece673 (by decide) (by decide)
  · trivial

private theorem piece675 : checked node1382 6 (some (0,![(5,37),(0,38),(3,13),(0,38)])) ![(3,37),(0,38),(1,15),(0,0)] := endPiece (transfer piece674 (by decide) (by decide))

private theorem piece676 : checked node1383 7 none ![(9,37),(5,38),(8,8),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece663 (by decide) (by decide)
  · trivial
  · exact transfer piece675 (by decide) (by decide)

private theorem piece677 : checked node1384 7 (some (1,![(11,37),(9,38),(0,31),(17,31)])) ![(9,37),(5,38),(8,8),(9,38)] := endPiece (transfer piece676 (by decide) (by decide))

private theorem piece678 : checked node1385 8 none ![(15,37),(13,38),(0,27),(24,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece662 (by decide) (by decide)
  · exact transfer piece677 (by decide) (by decide)
  · trivial

private theorem piece679 : checked node1386 8 (some (0,![(17,37),(15,38),(0,25),(0,31)])) ![(15,37),(13,38),(0,27),(24,24)] := endPiece (transfer piece678 (by decide) (by decide))

private theorem piece680 : checked node1387 9 none ![(20,37),(20,38),(0,19),(0,19)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece659 (by decide) (by decide)
  · exact transfer piece660 (by decide) (by decide)
  · exact transfer piece661 (by decide) (by decide)
  · exact transfer piece679 (by decide) (by decide)

private theorem piece681 : checked node1388 9 none ![(1,37),(20,38),(0,19),(0,19)] := splitPiece (transfer piece642 (by decide) (by decide)) (transfer piece680 (by decide) (by decide))

private theorem piece682 : checked node1032 8 none ![(14,14),(13,38),(0,17),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece447 (by decide) (by decide)
  · exact transfer piece448 (by decide) (by decide)
  · exact transfer piece461 (by decide) (by decide)

private theorem piece683 : checked node1033 8 (some (4,![(1,11),(19,38),(0,11),(17,38)])) ![(14,14),(13,38),(0,17),(5,38)] := endPiece (transfer piece682 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece684 : checked node264 8 (some (4,![(1,11),(19,38),(0,11),(17,38)])) ![(1,15),(14,14),(0,17),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece685 : checked node95 8 (some (4,![(1,11),(19,38),(0,11),(17,38)])) ![(1,15),(13,38),(14,14),(5,38)] := by decide

private theorem piece686 : checked node1069 8 (some (4,![(1,11),(19,38),(0,11),(17,38)])) ![(1,15),(13,38),(0,17),(14,14)] := endPiece (transfer piece480 (by decide) (by decide))

private theorem piece687 : checked node1389 9 none ![(1,10),(20,38),(0,9),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece683 (by decide) (by decide)
  · exact transfer piece684 (by decide) (by decide)
  · exact transfer piece685 (by decide) (by decide)
  · exact transfer piece686 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece688 : checked node1394 6 (some (0,![(11,25),(3,38),(0,27),(21,38)])) ![(9,27),(8,8),(0,29),(17,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece689 : checked node1398 6 none ![(9,18),(1,19),(8,8),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece690 : checked node0 5 none ![(22,22),(0,27),(1,15),(1,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece691 : checked node1399 5 none ![(22,22),(0,13),(1,15),(20,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece692 : checked node1404 5 none ![(22,22),(14,27),(1,15),(20,38)] := by decide

private theorem piece693 : checked node1405 5 none ![(22,22),(0,27),(1,15),(20,38)] := splitPiece (transfer piece691 (by decide) (by decide)) (transfer piece692 (by decide) (by decide))

private theorem piece694 : checked node1406 5 none ![(22,22),(0,27),(1,15),(1,38)] := splitPiece (transfer piece690 (by decide) (by decide)) (transfer piece693 (by decide) (by decide))

private theorem piece695 : checked node1407 5 (some (1,![(15,31),(0,23),(5,11),(9,35)])) ![(22,22),(0,27),(1,15),(1,38)] := endPiece (transfer piece694 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece696 : checked node1416 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(9,23),(11,31),(8,8),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece697 : checked node1425 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(24,37),(11,31),(8,8),(0,19)] := by decide

private theorem piece698 : checked node1426 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(9,37),(11,31),(8,8),(0,19)] := splitPiece (transfer piece696 (by decide) (by decide)) (transfer piece697 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece699 : checked node34 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(9,37),(11,31),(8,8),(20,38)] := by decide

private theorem piece700 : checked node1427 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(9,37),(11,31),(8,8),(0,38)] := splitPiece (transfer piece698 (by decide) (by decide)) (transfer piece699 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece701 : checked node21 4 (some (3,![(9,37),(13,29),(0,17),(0,38)])) ![(9,37),(11,31),(0,19),(8,8)] := by decide

private theorem piece702 : checked node1428 5 none ![(15,31),(19,23),(5,11),(9,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece700 (by decide) (by decide)
  · exact transfer piece701 (by decide) (by decide)

private theorem piece703 : checked node1429 5 (some (1,![(15,31),(0,23),(5,11),(9,35)])) ![(13,33),(22,22),(1,15),(1,38)] := midPiece (transfer piece702 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece704 : checked node15 5 (some (1,![(15,31),(0,23),(5,11),(9,35)])) ![(13,33),(0,27),(1,15),(22,22)] := by decide

private theorem piece705 : checked node1430 6 none ![(19,27),(1,19),(8,8),(17,27)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece695 (by decide) (by decide)
  · exact transfer piece703 (by decide) (by decide)
  · trivial
  · exact transfer piece704 (by decide) (by decide)

private theorem piece706 : checked node1431 6 none ![(9,27),(1,19),(8,8),(17,27)] := splitPiece (transfer piece689 (by decide) (by decide)) (transfer piece705 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece707 : checked node1398 6 none ![(9,18),(1,19),(8,8),(28,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece708 : checked node1399 5 none ![(22,22),(0,13),(1,15),(13,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece709 : checked node1433 5 none ![(22,22),(14,27),(1,15),(13,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece710 : checked node1401 5 none ![(22,22),(14,27),(1,15),(26,38)] := by decide

private theorem piece711 : checked node1434 5 none ![(22,22),(14,27),(1,15),(13,38)] := splitPiece (transfer piece709 (by decide) (by decide)) (transfer piece710 (by decide) (by decide))

private theorem piece712 : checked node1435 5 none ![(22,22),(0,27),(1,15),(13,38)] := splitPiece (transfer piece708 (by decide) (by decide)) (transfer piece711 (by decide) (by decide))

private theorem piece713 : checked node1436 5 (some (1,![(15,31),(0,23),(5,11),(21,38)])) ![(22,22),(0,27),(1,15),(13,38)] := endPiece (transfer piece712 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece714 : checked node1448 5 (some (1,![(15,31),(0,23),(5,11),(21,38)])) ![(13,33),(22,22),(1,15),(13,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece715 : checked node15 5 (some (1,![(15,31),(0,23),(5,11),(21,38)])) ![(13,33),(0,27),(1,15),(22,22)] := by decide

private theorem piece716 : checked node1449 6 none ![(19,27),(1,19),(8,8),(28,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece713 (by decide) (by decide)
  · exact transfer piece714 (by decide) (by decide)
  · trivial
  · exact transfer piece715 (by decide) (by decide)

private theorem piece717 : checked node1450 6 none ![(9,27),(1,19),(8,8),(28,38)] := splitPiece (transfer piece707 (by decide) (by decide)) (transfer piece716 (by decide) (by decide))

private theorem piece718 : checked node1451 6 none ![(9,27),(1,19),(8,8),(17,38)] := splitPiece (transfer piece706 (by decide) (by decide)) (transfer piece717 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece719 : checked node2 6 none ![(9,27),(20,38),(8,8),(17,38)] := by decide

private theorem piece720 : checked node1452 6 none ![(9,27),(1,38),(8,8),(17,38)] := splitPiece (transfer piece718 (by decide) (by decide)) (transfer piece719 (by decide) (by decide))

private theorem piece721 : checked node1453 6 (some (0,![(11,25),(3,38),(0,27),(21,38)])) ![(9,27),(1,38),(8,8),(17,38)] := endPiece (transfer piece720 (by decide) (by decide))

private theorem piece722 : checked node1454 7 none ![(15,21),(9,38),(0,21),(33,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece688 (by decide) (by decide)
  · exact transfer piece721 (by decide) (by decide)
  · trivial

private theorem piece723 : checked node1455 7 (some (2,![(3,27),(9,38),(0,21),(33,38)])) ![(18,18),(5,38),(0,25),(23,38)] := midPiece (transfer piece722 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece724 : checked node1457 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(16,16),(11,25),(0,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece725 : checked node1 6 none ![(16,16),(11,25),(17,25),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece726 : checked node1473 6 none ![(16,16),(11,25),(26,33),(7,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece727 : checked node1475 6 none ![(16,16),(11,25),(26,33),(15,22)] := by decide

private theorem piece728 : checked node1476 6 none ![(16,16),(11,25),(26,33),(7,22)] := splitPiece (transfer piece726 (by decide) (by decide)) (transfer piece727 (by decide) (by decide))

private theorem piece729 : checked node1477 6 none ![(16,16),(11,25),(17,33),(7,22)] := splitPiece (transfer piece725 (by decide) (by decide)) (transfer piece728 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece730 : checked node2 6 none ![(16,16),(11,25),(17,33),(23,38)] := by decide

private theorem piece731 : checked node1478 6 none ![(16,16),(11,25),(17,33),(7,38)] := splitPiece (transfer piece729 (by decide) (by decide)) (transfer piece730 (by decide) (by decide))

private theorem piece732 : checked node1479 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(16,16),(11,25),(17,33),(7,38)] := endPiece (transfer piece731 (by decide) (by decide))

private theorem piece733 : checked node1480 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(16,16),(11,25),(0,33),(7,38)] := splitPiece (transfer piece724 (by decide) (by decide)) (transfer piece732 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece734 : checked node1493 5 (some (4,![(1,23),(15,17),(0,35),(3,38)])) ![(8,8),(9,23),(0,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece735 : checked node403 5 (some (4,![(1,23),(15,17),(0,35),(3,38)])) ![(1,27),(9,23),(8,8),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece736 : checked node1505 5 (some (4,![(1,23),(15,17),(0,35),(3,38)])) ![(1,27),(9,23),(0,38),(8,8)] := by decide

private theorem piece737 : checked node1506 6 none ![(1,21),(16,16),(0,33),(7,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece734 (by decide) (by decide)
  · trivial
  · exact transfer piece735 (by decide) (by decide)
  · exact transfer piece736 (by decide) (by decide)

private theorem piece738 : checked node1507 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(1,21),(16,16),(0,33),(7,38)] := endPiece (transfer piece737 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece739 : checked node434 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(1,21),(11,25),(16,16),(7,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece740 : checked node1509 6 (some (3,![(1,21),(13,23),(0,31),(11,38)])) ![(1,21),(11,25),(0,33),(16,16)] := by decide

private theorem piece741 : checked node1510 7 none ![(1,16),(18,18),(0,25),(23,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece733 (by decide) (by decide)
  · exact transfer piece738 (by decide) (by decide)
  · exact transfer piece739 (by decide) (by decide)
  · exact transfer piece740 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece742 : checked node1511 7 none ![(17,31),(18,18),(0,25),(23,38)] := by decide

private theorem piece743 : checked node1512 7 none ![(1,31),(18,18),(0,25),(23,38)] := splitPiece (transfer piece741 (by decide) (by decide)) (transfer piece742 (by decide) (by decide))

private theorem piece744 : checked node1513 7 (some (2,![(3,27),(9,38),(0,21),(33,38)])) ![(1,31),(18,18),(0,25),(23,38)] := endPiece (transfer piece743 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece745 : checked node95 7 (some (2,![(3,27),(9,38),(0,21),(33,38)])) ![(1,31),(5,38),(18,18),(23,38)] := by decide

private theorem piece746 : checked node1514 8 none ![(5,25),(13,37),(0,17),(38,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece723 (by decide) (by decide)
  · exact transfer piece744 (by decide) (by decide)
  · exact transfer piece745 (by decide) (by decide)
  · trivial

private theorem piece747 : checked node1515 8 (some (0,![(7,23),(15,35),(0,15),(9,38)])) ![(5,25),(13,37),(0,17),(38,38)] := endPiece (transfer piece746 (by decide) (by decide))

private theorem piece748 : checked node1516 9 none ![(11,19),(20,29),(0,9),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece747 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece749 : checked node1087 8 (some (0,![(7,19),(25,38),(0,9),(9,35)])) ![(14,14),(23,38),(0,11),(5,38)] := by decide

private theorem piece750 : checked node1122 8 (some (0,![(7,19),(25,38),(0,9),(9,35)])) ![(5,21),(23,38),(0,11),(14,14)] := endPiece (transfer piece518 (by decide) (by decide))

private theorem piece751 : checked node1123 9 none ![(11,15),(30,38),(0,4),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece749 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece750 (by decide) (by decide)

private theorem piece752 : checked node1168 8 none ![(11,25),(23,38),(8,8),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece541 (by decide) (by decide)

private theorem piece753 : checked node1169 8 (some (0,![(13,23),(25,38),(0,9),(9,35)])) ![(11,25),(23,38),(8,8),(5,38)] := endPiece (transfer piece752 (by decide) (by decide))

private theorem piece754 : checked node1191 8 none ![(13,23),(25,38),(0,9),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece559 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece755 : checked node1192 8 (some (0,![(13,23),(25,38),(0,9),(9,35)])) ![(11,25),(23,38),(0,11),(8,8)] := midPiece (transfer piece754 (by decide) (by decide))

private theorem piece756 : checked node1193 9 none ![(16,19),(30,38),(0,4),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece753 (by decide) (by decide)
  · exact transfer piece755 (by decide) (by decide)

private theorem piece757 : checked node1194 9 none ![(11,19),(30,38),(0,4),(20,24)] := splitPiece (transfer piece751 (by decide) (by decide)) (transfer piece756 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece758 : checked node1087 8 (some (0,![(7,19),(25,38),(0,9),(13,38)])) ![(14,14),(23,38),(0,11),(9,38)] := by decide

private theorem piece759 : checked node1122 8 (some (0,![(7,19),(25,38),(0,9),(13,38)])) ![(5,21),(23,38),(0,11),(14,14)] := endPiece (transfer piece518 (by decide) (by decide))

private theorem piece760 : checked node1123 9 none ![(11,15),(30,38),(0,4),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece758 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece759 (by decide) (by decide)

private theorem piece761 : checked node1168 8 none ![(11,25),(23,38),(8,8),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece541 (by decide) (by decide)

private theorem piece762 : checked node1169 8 (some (0,![(13,23),(25,38),(0,9),(13,38)])) ![(11,25),(23,38),(8,8),(9,38)] := endPiece (transfer piece761 (by decide) (by decide))

private theorem piece763 : checked node1517 9 none ![(16,19),(30,38),(0,4),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece762 (by decide) (by decide)
  · trivial

private theorem piece764 : checked node1518 9 none ![(11,19),(30,38),(0,4),(25,29)] := splitPiece (transfer piece760 (by decide) (by decide)) (transfer piece763 (by decide) (by decide))

private theorem piece765 : checked node1519 9 none ![(11,19),(30,38),(0,4),(20,29)] := splitPiece (transfer piece757 (by decide) (by decide)) (transfer piece764 (by decide) (by decide))

private theorem piece766 : checked node1220 8 none ![(14,14),(23,38),(0,17),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece582 (by decide) (by decide)
  · exact transfer piece596 (by decide) (by decide)

private theorem piece767 : checked node1221 8 (some (4,![(9,17),(29,38),(3,11),(17,27)])) ![(14,14),(23,38),(0,17),(5,38)] := endPiece (transfer piece766 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece768 : checked node95 8 (some (4,![(9,17),(29,38),(3,11),(17,27)])) ![(5,21),(23,38),(14,14),(5,38)] := by decide

private theorem piece769 : checked node1069 8 (some (4,![(9,17),(29,38),(3,11),(17,27)])) ![(5,21),(23,38),(0,17),(14,14)] := endPiece (transfer piece610 (by decide) (by decide))

private theorem piece770 : checked node1520 9 none ![(11,15),(30,38),(5,9),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece767 (by decide) (by decide)
  · trivial
  · exact transfer piece768 (by decide) (by decide)
  · exact transfer piece769 (by decide) (by decide)

private theorem piece771 : checked node1169 8 (some (0,![(13,23),(25,38),(0,15),(9,35)])) ![(11,25),(23,38),(8,8),(5,38)] := endPiece (transfer piece752 (by decide) (by decide))

private theorem piece772 : checked node1068 8 none ![(13,23),(25,38),(0,15),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece620 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece773 : checked node1225 8 (some (0,![(13,23),(25,38),(0,15),(9,35)])) ![(11,25),(23,38),(0,17),(8,8)] := midPiece (transfer piece772 (by decide) (by decide))

private theorem piece774 : checked node1226 9 none ![(16,19),(30,38),(5,9),(20,24)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece771 (by decide) (by decide)
  · exact transfer piece773 (by decide) (by decide)

private theorem piece775 : checked node1521 9 none ![(11,19),(30,38),(5,9),(20,24)] := splitPiece (transfer piece770 (by decide) (by decide)) (transfer piece774 (by decide) (by decide))

private theorem piece776 : checked node1220 8 none ![(14,14),(23,38),(0,17),(9,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece582 (by decide) (by decide)
  · exact transfer piece596 (by decide) (by decide)

private theorem piece777 : checked node1221 8 (some (1,![(7,19),(27,38),(1,13),(17,37)])) ![(14,14),(23,38),(0,17),(9,38)] := endPiece (transfer piece776 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece778 : checked node95 8 (some (1,![(7,19),(27,38),(1,13),(17,37)])) ![(5,21),(23,38),(14,14),(9,38)] := by decide

private theorem piece779 : checked node1069 8 (some (1,![(7,19),(27,38),(1,13),(17,37)])) ![(5,21),(23,38),(0,17),(14,14)] := endPiece (transfer piece610 (by decide) (by decide))

private theorem piece780 : checked node1522 9 none ![(11,15),(30,38),(5,9),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece777 (by decide) (by decide)
  · trivial
  · exact transfer piece778 (by decide) (by decide)
  · exact transfer piece779 (by decide) (by decide)

private theorem piece781 : checked node1169 8 (some (0,![(13,23),(25,38),(0,15),(13,38)])) ![(11,25),(23,38),(8,8),(9,38)] := endPiece (transfer piece761 (by decide) (by decide))

private theorem piece782 : checked node1517 9 none ![(16,19),(30,38),(5,9),(25,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece781 (by decide) (by decide)
  · trivial

private theorem piece783 : checked node1523 9 none ![(11,19),(30,38),(5,9),(25,29)] := splitPiece (transfer piece780 (by decide) (by decide)) (transfer piece782 (by decide) (by decide))

private theorem piece784 : checked node1524 9 none ![(11,19),(30,38),(5,9),(20,29)] := splitPiece (transfer piece775 (by decide) (by decide)) (transfer piece783 (by decide) (by decide))

private theorem piece785 : checked node1525 9 none ![(11,19),(30,38),(0,9),(20,29)] := splitPiece (transfer piece765 (by decide) (by decide)) (transfer piece784 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece786 : checked node1084 7 (some (0,![(11,17),(17,38),(0,23),(3,38)])) ![(9,19),(15,38),(8,8),(0,38)] := by decide

private theorem piece787 : checked node1219 7 (some (0,![(11,17),(17,38),(0,23),(3,38)])) ![(9,19),(15,38),(0,25),(8,8)] := endPiece (transfer piece595 (by decide) (by decide))

private theorem piece788 : checked node1220 8 none ![(14,14),(23,38),(0,17),(15,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece786 (by decide) (by decide)
  · exact transfer piece787 (by decide) (by decide)

private theorem piece789 : checked node1221 8 (some (0,![(7,23),(25,38),(0,15),(19,38)])) ![(14,14),(23,38),(0,17),(15,38)] := endPiece (transfer piece788 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece790 : checked node95 8 (some (0,![(7,23),(25,38),(0,15),(19,38)])) ![(5,25),(23,38),(14,14),(15,38)] := by decide

private theorem piece791 : checked node1526 9 none ![(11,19),(30,38),(0,9),(30,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece789 (by decide) (by decide)
  · trivial
  · exact transfer piece790 (by decide) (by decide)
  · trivial

private theorem piece792 : checked node1527 9 none ![(11,19),(30,38),(0,9),(20,38)] := splitPiece (transfer piece785 (by decide) (by decide)) (transfer piece791 (by decide) (by decide))

private theorem piece793 : checked node1528 9 none ![(11,19),(20,38),(0,9),(20,38)] := splitPiece (transfer piece748 (by decide) (by decide)) (transfer piece792 (by decide) (by decide))

private theorem piece794 : checked node1529 9 none ![(1,19),(20,38),(0,9),(20,38)] := splitPiece (transfer piece687 (by decide) (by decide)) (transfer piece793 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece795 : checked node2 9 none ![(1,19),(20,38),(10,19),(20,38)] := by decide

private theorem piece796 : checked node1530 9 none ![(1,19),(20,38),(0,19),(20,38)] := splitPiece (transfer piece794 (by decide) (by decide)) (transfer piece795 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece797 : checked node1262 7 (some (4,![(23,25),(11,38),(0,29),(1,38)])) ![(19,29),(30,30),(0,35),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece798 : checked node1265 7 (some (4,![(23,25),(11,38),(0,29),(1,38)])) ![(19,29),(5,38),(30,30),(0,38)] := by decide

private theorem piece799 : checked node1305 7 (some (4,![(23,25),(11,38),(0,29),(1,38)])) ![(19,29),(5,38),(0,35),(30,30)] := endPiece (transfer piece656 (by decide) (by decide))

private theorem piece800 : checked node1306 8 none ![(24,24),(13,38),(0,27),(5,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece797 (by decide) (by decide)
  · exact transfer piece798 (by decide) (by decide)
  · exact transfer piece799 (by decide) (by decide)

private theorem piece801 : checked node1307 8 (some (4,![(19,37),(19,38),(0,21),(17,38)])) ![(24,24),(13,38),(0,27),(5,38)] := endPiece (transfer piece800 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece802 : checked node1542 8 (some (4,![(19,37),(19,38),(0,21),(17,38)])) ![(15,37),(24,24),(0,27),(5,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece803 : checked node95 8 (some (4,![(19,37),(19,38),(0,21),(17,38)])) ![(15,37),(13,38),(24,24),(5,38)] := by decide

private theorem piece804 : checked node1386 8 (some (4,![(19,37),(19,38),(0,21),(17,38)])) ![(15,37),(13,38),(0,27),(24,24)] := endPiece (transfer piece678 (by decide) (by decide))

private theorem piece805 : checked node1543 9 none ![(20,37),(20,38),(0,19),(20,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece801 (by decide) (by decide)
  · exact transfer piece802 (by decide) (by decide)
  · exact transfer piece803 (by decide) (by decide)
  · exact transfer piece804 (by decide) (by decide)

private theorem piece806 : checked node1544 9 none ![(1,37),(20,38),(0,19),(20,38)] := splitPiece (transfer piece796 (by decide) (by decide)) (transfer piece805 (by decide) (by decide))

private theorem piece807 : checked node1545 9 none ![(1,37),(20,38),(0,19),(0,38)] := splitPiece (transfer piece681 (by decide) (by decide)) (transfer piece806 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece808 : checked node1565 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(13,25),(13,38),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece809 : checked node1575 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(26,38),(13,25),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece810 : checked node1582 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(26,38),(13,25),(10,19)] := by decide

private theorem piece811 : checked node1583 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(26,38),(13,25),(0,19)] := splitPiece (transfer piece809 (by decide) (by decide)) (transfer piece810 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece812 : checked node1584 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(26,38),(26,38),(0,19)] := by decide

private theorem piece813 : checked node1585 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(26,38),(13,38),(0,19)] := splitPiece (transfer piece811 (by decide) (by decide)) (transfer piece812 (by decide) (by decide))

private theorem piece814 : checked node1586 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(13,38),(13,38),(0,19)] := splitPiece (transfer piece808 (by decide) (by decide)) (transfer piece813 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece815 : checked node34 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(13,38),(13,38),(20,38)] := by decide

private theorem piece816 : checked node1587 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(22,22),(13,38),(13,38),(0,38)] := splitPiece (transfer piece814 (by decide) (by decide)) (transfer piece815 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece817 : checked node780 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(1,37),(22,22),(13,38),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece818 : checked node1377 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(1,37),(13,38),(22,22),(0,38)] := by decide

set_option maxHeartbeats 0 in
private theorem piece819 : checked node34 8 (some (3,![(1,37),(15,38),(15,38),(0,38)])) ![(1,37),(13,38),(13,38),(22,22)] := by decide

private theorem piece820 : checked node1588 9 none ![(1,37),(20,38),(20,38),(0,38)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece816 (by decide) (by decide)
  · exact transfer piece817 (by decide) (by decide)
  · exact transfer piece818 (by decide) (by decide)
  · exact transfer piece819 (by decide) (by decide)

private theorem piece821 : checked node1589 9 none ![(1,37),(20,38),(0,38),(0,38)] := splitPiece (transfer piece807 (by decide) (by decide)) (transfer piece820 (by decide) (by decide))

private theorem piece822 : checked node1590 9 none ![(1,37),(0,38),(0,38),(0,38)] := splitPiece (transfer piece445 (by decide) (by decide)) (transfer piece821 (by decide) (by decide))

private theorem dead : checked node1590 9 none (cap) := transfer piece822 rfl (by decide)

def Witness (v : Fin 4 → ℝ) (L : ℝ) : Prop :=
  ∃ (S : Schedule 4) (N : ℝ), Patrols S ∧ S.v=v ∧ S.L=L ∧ 0≤N ∧
    (∀ t, N ≤ t → S.pos 0 t≠0) ∧ (∀ t, N ≤ t → S.pos 0 t≠S.L)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : Witness v L)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![36,48,48,96] : Fin 4 → ℝ) i) : 2*L ≤ 228*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<19) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node1590 9 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1,cost2,cost3,cost4,cost5] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    fin_cases i <;> first | decide | exact (left (z+N) (by linarith) hit).elim
  · intro i z late hit
    fin_cases i <;> first | decide | exact (right (z+N) (by linarith) hit).elim

theorem alternatives {a b c d L : ℝ} (w : Witness ![a,b,c,d] L)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(19/6:ℝ)*a ∨ U<(19/8:ℝ)*c ∨ U<(19/16:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/228) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end Omitted3448

end Patrolling
