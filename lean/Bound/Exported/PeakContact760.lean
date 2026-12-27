import Bound.ContactMetric

namespace Patrolling

namespace PeakContact760

def pos (i : Fin 1) (j : Fin 30) : ℕ :=
  (#[#[0,2652,9132,16680,18252,21240,25800,30360,34920,41892,44040,50880,53160,60000,62280,69120,71400,73560,80520,83520,94200,95040,98640,104040,110436,113160,124560,124560,124560,128160]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[9120,53160,29520,29520]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,5,5,7,7,11,11,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,29,29,29,29,33,33,35,35,39,39,39,39,39,39,41,41,45,45,47,47,51,51,51,51,51,51,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,3,3,5,5,7,7,9,9,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,33,33,33,33,33,33,35],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,11,11,11,11,15,15,15,15,17,17,17,17,21,21,23,23,25,25,29,29,29,29,31,31,35,35,37,37,39,39,43,43,43,43,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,11,11,11,11,15,15,15,15,17,17,17,17,21,21,23,23,25,25,29,29,29,29,31,31,35,35,37,37,39,39,43,43,43,43,43,43,45]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,5,5,7,7,11,11,13,13,13,13,15,15,17,17,19,19,23,23,23,23,25,25,27,27,29,29,31,31,35,35,35,35,37,37,39,39,39,39,45,45,47,47,47,47,49,49,51,51,51,51,58,58,58,58,58,58,58,58],
    #[23,25,25,29,29,31,31,33,33,35,35,35,35,37,37,39,39,43,43,43,43,45,45,47,47,49,49,51,51,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[13,15,15,17,17,21,21,21,21,21,21,25,25,25,25,29,29,33,33,33,33,35,35,37,37,39,39,39,39,43,43,45,45,45,45,47,47,49,49,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[13,15,15,17,17,21,21,21,21,21,21,25,25,25,25,29,29,33,33,33,33,35,35,37,37,39,39,39,39,43,43,45,45,45,45,47,47,49,49,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6080,35440,19680,19680]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,3,3,5,5,5,5,5,5,9,9,11,11,13,13,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,29,29,35,35,35,35,39,39,39,39,39,39,43,43,47,47,47,47,51,51,51,51,51,51,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,5,5,7,7,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,39,39,39,39,39,39,39],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,11,11,11,11,15,15,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,35,35,35,35,35,35,39,39,39,39,39,39,47,47,47,47,47,47,47],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,11,11,11,11,15,15,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,35,35,35,35,35,35,39,39,39,39,39,39,47,47,47,47,47,47,47]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,3,3,5,5,11,11,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,35,35,39,39,39,39,45,45,45,45,47,47,47,47,51,51,51,51,58,58,58,58,58,58,58,58],
    #[17,17,17,21,21,23,23,25,25,25,25,27,27,29,29,31,31,35,35,35,35,39,39,39,39,43,43,43,43,47,47,47,47,47,47,51,51,51,51,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[9,11,11,13,13,17,17,17,17,17,17,21,21,21,21,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,39,39,39,39,45,45,45,45,51,51,51,51,51,51,51,51,58,58,58,58,58,58,58,58,58,58,58,58],
    #[9,11,11,13,13,17,17,17,17,17,17,21,21,21,21,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,39,39,39,39,45,45,45,45,51,51,51,51,51,51,51,51,58,58,58,58,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4560,26580,14760,14760]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,3,3,5,5,5,5,7,7,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,29,29,35,35,35,35,39,39,39,39,39,39,45,45,47,47,47,47,51,51,51,51,51,51,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,5,5,7,7,11,11,13,13,15,15,17,17,19,19,21,21,21,21,25,25,25,25,29,29,29,29,33,33,35,35,39,39,39,39,43,43,43,43,43,43,45],
    #[0,0,0,0,0,0,1,1,3,3,3,3,5,5,5,5,9,9,13,13,13,13,17,17,17,17,21,21,21,21,25,25,25,25,25,25,29,29,29,29,35,35,35,35,39,39,39,39,43,43,43,43,47,47,47,47,47,47,51],
    #[0,0,0,0,0,0,1,1,3,3,3,3,5,5,5,5,9,9,13,13,13,13,17,17,17,17,21,21,21,21,25,25,25,25,25,25,29,29,29,29,35,35,35,35,39,39,39,39,43,43,43,43,47,47,47,47,47,47,51]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,3,3,5,5,9,9,11,11,11,11,13,13,15,15,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,35,35,39,39,39,39,45,45,45,45,45,45,47,47,51,51,51,51,58,58,58,58,58,58,58,58],
    #[13,13,13,17,17,19,19,21,21,21,21,23,23,25,25,27,27,29,29,31,31,35,35,35,35,39,39,39,39,43,43,43,43,45,45,47,47,47,47,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[5,7,7,11,11,15,15,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,39,39,39,39,39,39,43,43,43,43,47,47,47,47,51,51,51,51,57,57,57,57,58,58,58,58,58,58,58,58],
    #[5,7,7,11,11,15,15,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,39,39,39,39,39,39,43,43,43,43,47,47,47,47,51,51,51,51,57,57,57,57,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[3040,17720,9840,9840]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,3,3,5,5,5,5,7,7,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,31,31,35,35,35,35,39,39,39,39,43,43,45,45,47,47,47,47,51,51,51,51,51,51,57],
    #[0,0,0,0,0,0,0,0,1,1,3,3,3,3,5,5,7,7,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,25,25,29,29,29,29,35,35,35,35,37,37,39,39,39,39,43,43,47,47,47,47,47,47,49],
    #[0,0,0,0,0,0,3,3,3,3,5,5,5,5,9,9,11,11,15,15,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,35,35,39,39,39,39,39,39,41,41,45,45,45,45,51,51,51,51,51,51,51],
    #[0,0,0,0,0,0,3,3,3,3,5,5,5,5,9,9,11,11,15,15,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,35,35,39,39,39,39,39,39,41,41,45,45,45,45,51,51,51,51,51,51,51]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,3,3,5,5,9,9,11,11,11,11,13,13,15,15,17,17,21,21,21,21,25,25,25,25,29,29,29,29,33,33,35,35,35,35,39,39,39,39,43,43,43,43,45,45,47,47,51,51,51,51,57,57,57,57,57,57,58,58],
    #[7,9,9,13,13,15,15,17,17,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,35,35,35,35,39,39,39,39,39,39,43,43,45,45,49,49,49,49,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58],
    #[5,5,5,9,9,13,13,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,37,37,39,39,39,39,45,45,47,47,47,47,51,51,51,51,51,51,58,58,58,58,58,58,58,58],
    #[5,5,5,9,9,13,13,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,37,37,39,39,39,39,45,45,47,47,47,47,51,51,51,51,51,51,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost4 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2280,13290,7380,7380]][i.val]! : Array ℕ)[j.val]!

private def lo4 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,5,5,9,9,11,11,13,13,15,15,17,17,17,17,21,21,23,23,25,25,27,27,29,29,31,31,31,31,35,35,37,37,39,39,39,39,43,43,45,45,47,47,49,49,51,51,51,51,51,51,57],
    #[0,0,0,0,0,0,3,3,3,3,3,3,5,5,7,7,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,27,27,29,29,31,31,37,37,37,37,39,39,39,39,43,43,45,45,49,49,49,49,49,49,51],
    #[0,0,0,0,1,1,5,5,5,5,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,33,33,35,35,39,39,39,39,39,39,43,43,45,45,47,47,51,51,51,51,51,51,51],
    #[0,0,0,0,1,1,5,5,5,5,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,29,29,33,33,35,35,39,39,39,39,39,39,43,43,45,45,47,47,51,51,51,51,51,51,51]][i.val]! : Array ℕ)[j.val]!

private def hi4 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[1,3,3,5,5,9,9,9,9,11,11,13,13,15,15,17,17,21,21,21,21,23,23,25,25,27,27,29,29,31,31,35,35,35,35,37,37,39,39,43,43,43,43,45,45,47,47,49,49,51,51,57,57,57,57,57,57,58,58],
    #[5,5,5,11,11,13,13,15,15,15,15,17,17,19,19,21,21,25,25,25,25,29,29,29,29,33,33,35,35,37,37,39,39,39,39,39,39,43,43,47,47,47,47,49,49,51,51,51,51,57,57,58,58,58,58,58,58,58,58],
    #[3,5,5,5,5,11,11,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,35,35,35,35,37,37,39,39,39,39,45,45,45,45,47,47,49,49,51,51,51,51,58,58,58,58,58,58,58,58],
    #[3,5,5,5,5,11,11,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,35,35,35,35,37,37,39,39,39,39,45,45,45,45,47,47,49,49,51,51,51,51,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost5 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6840,39870,22140,22140]][i.val]! : Array ℕ)[j.val]!

private def lo5 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[0,0,0,0,1,1,5,5,5,5,5,5,9,9,11,11,13,13,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,29,29,35,35,35,35,39,39,39,39,39,39,43,43,45,45,47,47,51,51,51,51,51,51,51],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,5,5,9,9,11,11,13,13,15,15,15,15,17,17,19,19,25,25,25,25,25,25,29,29,31,31,33,33,39,39,39,39,39,39,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,5,5,9,9,11,11,13,13,15,15,17,17,17,17,21,21,21,21,23,23,25,25,27,27,33,33,33,33,35,35,37,37,39,39,39,39,45,45,45,45,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,5,5,9,9,11,11,13,13,15,15,17,17,17,17,21,21,21,21,23,23,25,25,27,27,33,33,33,33,35,35,37,37,39,39,39,39,45,45,45,45,45,45,47]][i.val]! : Array ℕ)[j.val]!

private def hi5 (i : Fin 4) (j : Fin 59) : ℕ :=
  (#[#[3,5,5,5,5,11,11,11,11,13,13,15,15,17,17,17,17,21,21,21,21,25,25,25,25,29,29,29,29,35,35,35,35,35,35,39,39,39,39,45,45,45,45,47,47,49,49,51,51,51,51,58,58,58,58,58,58,58,58],
    #[17,19,19,21,21,25,25,25,25,27,27,29,29,31,31,35,35,37,37,39,39,39,39,39,39,45,45,45,45,47,47,49,49,51,51,51,51,51,51,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58],
    #[11,11,11,15,15,17,17,17,17,19,19,21,21,23,23,25,25,29,29,29,29,33,33,35,35,37,37,39,39,39,39,39,39,43,43,45,45,47,47,51,51,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58],
    #[11,11,11,15,15,17,17,17,17,19,19,21,21,23,23,25,25,29,29,29,29,33,33,35,35,37,37,39,39,39,39,39,39,43,43,45,45,47,47,51,51,51,51,51,51,57,57,58,58,58,58,58,58,58,58,58,58,58,58]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 5 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1],![cost0,cost4,cost5],![cost0,cost5,cost4]]

private def lo : Fin 5 → Fin 3 → Fin 4 → MetricCell 29 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1],![lo0,lo4,lo5],![lo0,lo5,lo4]]

private def hi : Fin 5 → Fin 3 → Fin 4 → MetricCell 29 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1],![hi0,hi4,hi5],![hi0,hi5,hi4]]

private def angle (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 5 → ℝ := ![2/3,1/2,1/3,1/4,3/4]

private def node0 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 27 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .endState node1

private def node3 : MidTree 4 := .ask 15 ![.empty, node2, .empty, .empty]

private def node4 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node5 : MidTree 4 := .split 3 16 node3 node4

private def node6 : MidTree 4 := .split 1 34 node0 node5

private def node7 : MidTree 4 := .split 3 22 node6 node4

private def node8 : MidTree 4 := .split 1 50 node5 node5

private def node9 : MidTree 4 := .split 3 22 node8 node4

private def node10 : MidTree 4 := .split 1 42 node7 node9

private def node11 : MidTree 4 := .split 3 34 node10 node4

private def node12 : MidTree 4 := .endState node11

private def node13 : MidTree 4 := .split 2 14 node3 node4

private def node14 : MidTree 4 := .split 1 42 node13 node13

private def node15 : MidTree 4 := .split 2 29 node14 node4

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .ask 7 ![.empty, .empty, node12, node16]

private def node18 : MidTree 4 := .midState node17

private def node19 : MidTree 4 := .midState node0

private def node20 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, node19]

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .ask 26 ![.empty, .empty, .empty, .empty]

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 14 ![.empty, node23, .empty, .empty]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 7 ![.empty, node21, .empty, node25]

private def node27 : MidTree 4 := .endState node26

private def node28 : MidTree 4 := .ask 19 ![.empty, .empty, node19, .empty]

private def node29 : MidTree 4 := .endState node28

private def node30 : MidTree 4 := .ask 7 ![.empty, node29, node25, .empty]

private def node31 : MidTree 4 := .endState node30

private def node32 : MidTree 4 := .ask 0 ![.empty, .empty, node27, node31]

private def node33 : MidTree 4 := .split 1 34 node0 node32

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .endState node0

private def node36 : MidTree 4 := .ask 17 ![.empty, node35, .empty, .empty]

private def node37 : MidTree 4 := .endState node36

private def node38 : MidTree 4 := .askAt 1 10 ![.empty, node19, node37, .empty]

private def node39 : MidTree 4 := .endState node38

private def node40 : MidTree 4 := .ask 2 ![node34, .empty, .empty, node39]

private def node41 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node42 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node43 : MidTree 4 := .split 0 4 node42 node4

private def node44 : MidTree 4 := .split 3 30 node43 node43

private def node45 : MidTree 4 := .split 1 37 node44 node44

private def node46 : MidTree 4 := .split 0 2 node41 node45

private def node47 : MidTree 4 := .split 3 35 node43 node43

private def node48 : MidTree 4 := .split 1 37 node47 node47

private def node49 : MidTree 4 := .split 0 2 node41 node48

private def node50 : MidTree 4 := .split 3 32 node46 node49

private def node51 : MidTree 4 := .split 1 43 node44 node44

private def node52 : MidTree 4 := .split 0 2 node41 node51

private def node53 : MidTree 4 := .split 1 43 node47 node47

private def node54 : MidTree 4 := .split 0 2 node41 node53

private def node55 : MidTree 4 := .split 3 32 node52 node54

private def node56 : MidTree 4 := .split 1 40 node50 node55

private def node57 : MidTree 4 := .split 0 5 node56 node4

private def node58 : MidTree 4 := .split 3 27 node40 node57

private def node59 : MidTree 4 := .askAt 1 7 ![.empty, node19, .empty, node25]

private def node60 : MidTree 4 := .endState node59

private def node61 : MidTree 4 := .askAt 1 0 ![.empty, node19, node60, node31]

private def node62 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node63 : MidTree 4 := .midState node62

private def node64 : MidTree 4 := .ask 0 ![.empty, node63, node27, .empty]

private def node65 : MidTree 4 := .ask 0 ![.empty, .empty, node27, .empty]

private def node66 : MidTree 4 := .split 1 31 node62 node65

private def node67 : MidTree 4 := .split 3 32 node64 node66

private def node68 : MidTree 4 := .split 1 31 node62 node4

private def node69 : MidTree 4 := .split 3 32 node68 node68

private def node70 : MidTree 4 := .split 2 22 node67 node69

private def node71 : MidTree 4 := .split 1 40 node70 node65

private def node72 : MidTree 4 := .split 3 22 node61 node71

private def node73 : MidTree 4 := .endState node72

private def node74 : MidTree 4 := .ask 2 ![node73, .empty, .empty, node39]

private def node75 : MidTree 4 := .split 1 49 node44 node44

private def node76 : MidTree 4 := .split 0 2 node41 node75

private def node77 : MidTree 4 := .split 1 49 node47 node47

private def node78 : MidTree 4 := .split 0 2 node41 node77

private def node79 : MidTree 4 := .split 3 32 node76 node78

private def node80 : MidTree 4 := .split 1 55 node44 node44

private def node81 : MidTree 4 := .split 0 2 node41 node80

private def node82 : MidTree 4 := .split 1 55 node47 node47

private def node83 : MidTree 4 := .split 0 2 node41 node82

private def node84 : MidTree 4 := .split 3 32 node81 node83

private def node85 : MidTree 4 := .split 1 52 node79 node84

private def node86 : MidTree 4 := .split 0 5 node85 node4

private def node87 : MidTree 4 := .split 3 27 node74 node86

private def node88 : MidTree 4 := .split 1 46 node58 node87

private def node89 : MidTree 4 := .split 0 11 node88 node4

private def node90 : MidTree 4 := .split 3 40 node43 node43

private def node91 : MidTree 4 := .split 1 37 node90 node90

private def node92 : MidTree 4 := .split 0 2 node41 node91

private def node93 : MidTree 4 := .split 3 46 node43 node43

private def node94 : MidTree 4 := .split 1 37 node93 node93

private def node95 : MidTree 4 := .split 0 2 node41 node94

private def node96 : MidTree 4 := .split 3 43 node92 node95

private def node97 : MidTree 4 := .split 1 43 node90 node90

private def node98 : MidTree 4 := .split 0 2 node41 node97

private def node99 : MidTree 4 := .split 1 43 node93 node93

private def node100 : MidTree 4 := .split 0 2 node41 node99

private def node101 : MidTree 4 := .split 3 43 node98 node100

private def node102 : MidTree 4 := .split 1 40 node96 node101

private def node103 : MidTree 4 := .split 0 5 node102 node4

private def node104 : MidTree 4 := .split 3 51 node43 node43

private def node105 : MidTree 4 := .split 1 37 node104 node104

private def node106 : MidTree 4 := .split 0 2 node41 node105

private def node107 : MidTree 4 := .split 3 56 node43 node43

private def node108 : MidTree 4 := .split 1 37 node107 node107

private def node109 : MidTree 4 := .split 0 2 node41 node108

private def node110 : MidTree 4 := .split 3 53 node106 node109

private def node111 : MidTree 4 := .split 1 43 node104 node104

private def node112 : MidTree 4 := .split 0 2 node41 node111

private def node113 : MidTree 4 := .split 1 43 node107 node107

private def node114 : MidTree 4 := .split 0 2 node41 node113

private def node115 : MidTree 4 := .split 3 53 node112 node114

private def node116 : MidTree 4 := .split 1 40 node110 node115

private def node117 : MidTree 4 := .split 0 5 node116 node4

private def node118 : MidTree 4 := .split 3 48 node103 node117

private def node119 : MidTree 4 := .split 1 49 node90 node90

private def node120 : MidTree 4 := .split 0 2 node41 node119

private def node121 : MidTree 4 := .split 1 49 node93 node93

private def node122 : MidTree 4 := .split 0 2 node41 node121

private def node123 : MidTree 4 := .split 3 43 node120 node122

private def node124 : MidTree 4 := .split 1 55 node90 node90

private def node125 : MidTree 4 := .split 0 2 node41 node124

private def node126 : MidTree 4 := .split 1 55 node93 node93

private def node127 : MidTree 4 := .split 0 2 node41 node126

private def node128 : MidTree 4 := .split 3 43 node125 node127

private def node129 : MidTree 4 := .split 1 52 node123 node128

private def node130 : MidTree 4 := .split 0 5 node129 node4

private def node131 : MidTree 4 := .split 1 49 node104 node104

private def node132 : MidTree 4 := .split 0 2 node41 node131

private def node133 : MidTree 4 := .split 1 49 node107 node107

private def node134 : MidTree 4 := .split 0 2 node41 node133

private def node135 : MidTree 4 := .split 3 53 node132 node134

private def node136 : MidTree 4 := .split 1 55 node104 node104

private def node137 : MidTree 4 := .split 0 2 node41 node136

private def node138 : MidTree 4 := .split 1 55 node107 node107

private def node139 : MidTree 4 := .split 0 2 node41 node138

private def node140 : MidTree 4 := .split 3 53 node137 node139

private def node141 : MidTree 4 := .split 1 52 node135 node140

private def node142 : MidTree 4 := .split 0 5 node141 node4

private def node143 : MidTree 4 := .split 3 48 node130 node142

private def node144 : MidTree 4 := .split 1 46 node118 node143

private def node145 : MidTree 4 := .split 0 11 node144 node4

private def node146 : MidTree 4 := .split 3 37 node89 node145

private def node147 : MidTree 4 := .endState node146

private def node148 : MidTree 4 := .askAt 1 0 ![.empty, node19, node27, node31]

private def node149 : MidTree 4 := .endState node148

private def node150 : MidTree 4 := .askAt 1 10 ![.empty, node19, .empty, node37]

private def node151 : MidTree 4 := .endState node150

private def node152 : MidTree 4 := .ask 2 ![node149, .empty, node151, .empty]

private def node153 : MidTree 4 := .midState node4

private def node154 : MidTree 4 := .split 3 28 node35 node153

private def node155 : MidTree 4 := .askAt 3 17 ![.empty, node154, .empty, node153]

private def node156 : MidTree 4 := .split 1 29 node0 node155

private def node157 : MidTree 4 := .endState node156

private def node158 : MidTree 4 := .split 1 34 node0 node4

private def node159 : MidTree 4 := .midState node158

private def node160 : MidTree 4 := .split 2 24 node35 node159

private def node161 : MidTree 4 := .split 1 29 node62 node4

private def node162 : MidTree 4 := .midState node161

private def node163 : MidTree 4 := .askAt 2 17 ![.empty, node160, node162, .empty]

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 10 ![.empty, node35, node157, node164]

private def node166 : MidTree 4 := .midState node165

private def node167 : MidTree 4 := .ask 25 ![.empty, .empty, .empty, .empty]

private def node168 : MidTree 4 := .endState node167

private def node169 : MidTree 4 := .split 3 15 node3 node4

private def node170 : MidTree 4 := .endState node62

private def node171 : MidTree 4 := .ask 16 ![.empty, node170, .empty, .empty]

private def node172 : MidTree 4 := .split 3 15 node171 node4

private def node173 : MidTree 4 := .split 0 18 node169 node172

private def node174 : MidTree 4 := .split 1 46 node173 node173

private def node175 : MidTree 4 := .split 3 22 node174 node4

private def node176 : MidTree 4 := .split 1 34 node0 node175

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .split 2 13 node171 node4

private def node179 : MidTree 4 := .split 1 34 node0 node178

private def node180 : MidTree 4 := .endState node179

private def node181 : MidTree 4 := .askAt 1 7 ![node166, node168, node177, node180]

private def node182 : MidTree 4 := .split 0 11 node152 node181

private def node183 : MidTree 4 := .ask 2 ![node34, .empty, node151, .empty]

private def node184 : MidTree 4 := .split 0 11 node183 node4

private def node185 : MidTree 4 := .split 2 14 node182 node184

private def node186 : MidTree 4 := .split 2 31 node43 node43

private def node187 : MidTree 4 := .split 1 37 node186 node186

private def node188 : MidTree 4 := .split 0 2 node41 node187

private def node189 : MidTree 4 := .split 2 35 node43 node43

private def node190 : MidTree 4 := .split 1 37 node189 node189

private def node191 : MidTree 4 := .split 0 2 node41 node190

private def node192 : MidTree 4 := .split 2 33 node188 node191

private def node193 : MidTree 4 := .split 1 43 node186 node186

private def node194 : MidTree 4 := .split 0 2 node41 node193

private def node195 : MidTree 4 := .split 1 43 node189 node189

private def node196 : MidTree 4 := .split 0 2 node41 node195

private def node197 : MidTree 4 := .split 2 33 node194 node196

private def node198 : MidTree 4 := .split 1 40 node192 node197

private def node199 : MidTree 4 := .split 0 5 node198 node4

private def node200 : MidTree 4 := .split 2 39 node43 node43

private def node201 : MidTree 4 := .split 1 37 node200 node200

private def node202 : MidTree 4 := .split 0 2 node41 node201

private def node203 : MidTree 4 := .split 1 37 node43 node43

private def node204 : MidTree 4 := .split 0 2 node41 node203

private def node205 : MidTree 4 := .split 2 41 node202 node204

private def node206 : MidTree 4 := .split 1 43 node200 node200

private def node207 : MidTree 4 := .split 0 2 node41 node206

private def node208 : MidTree 4 := .split 1 43 node43 node43

private def node209 : MidTree 4 := .split 0 2 node41 node208

private def node210 : MidTree 4 := .split 2 41 node207 node209

private def node211 : MidTree 4 := .split 1 40 node205 node210

private def node212 : MidTree 4 := .split 0 5 node211 node4

private def node213 : MidTree 4 := .split 2 37 node199 node212

private def node214 : MidTree 4 := .split 1 49 node186 node186

private def node215 : MidTree 4 := .split 0 2 node41 node214

private def node216 : MidTree 4 := .split 1 49 node189 node189

private def node217 : MidTree 4 := .split 0 2 node41 node216

private def node218 : MidTree 4 := .split 2 33 node215 node217

private def node219 : MidTree 4 := .split 1 55 node186 node186

private def node220 : MidTree 4 := .split 0 2 node41 node219

private def node221 : MidTree 4 := .split 1 55 node189 node189

private def node222 : MidTree 4 := .split 0 2 node41 node221

private def node223 : MidTree 4 := .split 2 33 node220 node222

private def node224 : MidTree 4 := .split 1 52 node218 node223

private def node225 : MidTree 4 := .split 0 5 node224 node4

private def node226 : MidTree 4 := .split 1 49 node200 node200

private def node227 : MidTree 4 := .split 0 2 node41 node226

private def node228 : MidTree 4 := .split 1 49 node43 node43

private def node229 : MidTree 4 := .split 0 2 node41 node228

private def node230 : MidTree 4 := .split 2 41 node227 node229

private def node231 : MidTree 4 := .split 1 55 node200 node200

private def node232 : MidTree 4 := .split 0 2 node41 node231

private def node233 : MidTree 4 := .split 1 55 node43 node43

private def node234 : MidTree 4 := .split 0 2 node41 node233

private def node235 : MidTree 4 := .split 2 41 node232 node234

private def node236 : MidTree 4 := .split 1 52 node230 node235

private def node237 : MidTree 4 := .split 0 5 node236 node4

private def node238 : MidTree 4 := .split 2 37 node225 node237

private def node239 : MidTree 4 := .split 1 46 node213 node238

private def node240 : MidTree 4 := .split 0 11 node239 node4

private def node241 : MidTree 4 := .split 2 46 node43 node43

private def node242 : MidTree 4 := .split 1 37 node241 node241

private def node243 : MidTree 4 := .split 0 2 node41 node242

private def node244 : MidTree 4 := .split 2 48 node243 node204

private def node245 : MidTree 4 := .split 1 43 node241 node241

private def node246 : MidTree 4 := .split 0 2 node41 node245

private def node247 : MidTree 4 := .split 2 48 node246 node209

private def node248 : MidTree 4 := .split 1 40 node244 node247

private def node249 : MidTree 4 := .split 0 5 node248 node4

private def node250 : MidTree 4 := .split 2 53 node43 node43

private def node251 : MidTree 4 := .split 1 37 node250 node250

private def node252 : MidTree 4 := .split 0 2 node41 node251

private def node253 : MidTree 4 := .split 2 55 node252 node204

private def node254 : MidTree 4 := .split 1 43 node250 node250

private def node255 : MidTree 4 := .split 0 2 node41 node254

private def node256 : MidTree 4 := .split 2 55 node255 node209

private def node257 : MidTree 4 := .split 1 40 node253 node256

private def node258 : MidTree 4 := .split 0 5 node257 node4

private def node259 : MidTree 4 := .split 2 51 node249 node258

private def node260 : MidTree 4 := .split 1 49 node241 node241

private def node261 : MidTree 4 := .split 0 2 node41 node260

private def node262 : MidTree 4 := .split 2 48 node261 node229

private def node263 : MidTree 4 := .split 1 55 node241 node241

private def node264 : MidTree 4 := .split 0 2 node41 node263

private def node265 : MidTree 4 := .split 2 48 node264 node234

private def node266 : MidTree 4 := .split 1 52 node262 node265

private def node267 : MidTree 4 := .split 0 5 node266 node4

private def node268 : MidTree 4 := .split 1 49 node250 node250

private def node269 : MidTree 4 := .split 0 2 node41 node268

private def node270 : MidTree 4 := .split 2 55 node269 node229

private def node271 : MidTree 4 := .split 1 55 node250 node250

private def node272 : MidTree 4 := .split 0 2 node41 node271

private def node273 : MidTree 4 := .split 2 55 node272 node234

private def node274 : MidTree 4 := .split 1 52 node270 node273

private def node275 : MidTree 4 := .split 0 5 node274 node4

private def node276 : MidTree 4 := .split 2 51 node267 node275

private def node277 : MidTree 4 := .split 1 46 node259 node276

private def node278 : MidTree 4 := .split 0 11 node277 node4

private def node279 : MidTree 4 := .split 2 44 node240 node278

private def node280 : MidTree 4 := .split 2 29 node185 node279

private def node281 : MidTree 4 := .endState node280

private def node282 : MidTree 4 := .askAt 2 11 ![node18, .empty, node147, node281]

private def node283 : MidTree 4 := .endState node282

private def node284 : MidTree 4 := .ask 29 ![.empty, node283, .empty, .empty]

private def node285 : MidTree 4 := .endState node284

private def node286 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, node285]

private def node287 : MidTree 4 := .midState node286

private def node288 : MidTree 4 := .split 3 14 node3 node4

private def node289 : MidTree 4 := .split 1 42 node288 node288

private def node290 : MidTree 4 := .split 3 29 node289 node4

private def node291 : MidTree 4 := .endState node290

private def node292 : MidTree 4 := .split 2 16 node3 node4

private def node293 : MidTree 4 := .split 1 34 node0 node292

private def node294 : MidTree 4 := .split 2 22 node293 node4

private def node295 : MidTree 4 := .split 1 50 node292 node292

private def node296 : MidTree 4 := .split 2 22 node295 node4

private def node297 : MidTree 4 := .split 1 42 node294 node296

private def node298 : MidTree 4 := .split 2 34 node297 node4

private def node299 : MidTree 4 := .endState node298

private def node300 : MidTree 4 := .ask 7 ![.empty, .empty, node291, node299]

private def node301 : MidTree 4 := .midState node300

private def node302 : MidTree 4 := .ask 2 ![node149, .empty, .empty, node39]

private def node303 : MidTree 4 := .split 3 24 node35 node159

private def node304 : MidTree 4 := .askAt 2 17 ![.empty, node303, .empty, node162]

private def node305 : MidTree 4 := .endState node304

private def node306 : MidTree 4 := .split 2 28 node35 node153

private def node307 : MidTree 4 := .askAt 3 17 ![.empty, node306, node153, .empty]

private def node308 : MidTree 4 := .split 1 29 node0 node307

private def node309 : MidTree 4 := .endState node308

private def node310 : MidTree 4 := .ask 10 ![.empty, node35, node305, node309]

private def node311 : MidTree 4 := .midState node310

private def node312 : MidTree 4 := .split 3 13 node171 node4

private def node313 : MidTree 4 := .split 1 34 node0 node312

private def node314 : MidTree 4 := .endState node313

private def node315 : MidTree 4 := .split 2 15 node3 node4

private def node316 : MidTree 4 := .split 2 15 node171 node4

private def node317 : MidTree 4 := .split 0 18 node315 node316

private def node318 : MidTree 4 := .split 1 46 node317 node317

private def node319 : MidTree 4 := .split 2 22 node318 node4

private def node320 : MidTree 4 := .split 1 34 node0 node319

private def node321 : MidTree 4 := .endState node320

private def node322 : MidTree 4 := .askAt 1 7 ![node311, node168, node314, node321]

private def node323 : MidTree 4 := .split 0 11 node302 node322

private def node324 : MidTree 4 := .split 0 11 node40 node4

private def node325 : MidTree 4 := .split 3 14 node323 node324

private def node326 : MidTree 4 := .split 3 31 node43 node43

private def node327 : MidTree 4 := .split 1 37 node326 node326

private def node328 : MidTree 4 := .split 0 2 node41 node327

private def node329 : MidTree 4 := .split 3 33 node328 node49

private def node330 : MidTree 4 := .split 1 43 node326 node326

private def node331 : MidTree 4 := .split 0 2 node41 node330

private def node332 : MidTree 4 := .split 3 33 node331 node54

private def node333 : MidTree 4 := .split 1 40 node329 node332

private def node334 : MidTree 4 := .split 0 5 node333 node4

private def node335 : MidTree 4 := .split 3 39 node43 node43

private def node336 : MidTree 4 := .split 1 37 node335 node335

private def node337 : MidTree 4 := .split 0 2 node41 node336

private def node338 : MidTree 4 := .split 3 41 node337 node204

private def node339 : MidTree 4 := .split 1 43 node335 node335

private def node340 : MidTree 4 := .split 0 2 node41 node339

private def node341 : MidTree 4 := .split 3 41 node340 node209

private def node342 : MidTree 4 := .split 1 40 node338 node341

private def node343 : MidTree 4 := .split 0 5 node342 node4

private def node344 : MidTree 4 := .split 3 37 node334 node343

private def node345 : MidTree 4 := .split 1 49 node326 node326

private def node346 : MidTree 4 := .split 0 2 node41 node345

private def node347 : MidTree 4 := .split 3 33 node346 node78

private def node348 : MidTree 4 := .split 1 55 node326 node326

private def node349 : MidTree 4 := .split 0 2 node41 node348

private def node350 : MidTree 4 := .split 3 33 node349 node83

private def node351 : MidTree 4 := .split 1 52 node347 node350

private def node352 : MidTree 4 := .split 0 5 node351 node4

private def node353 : MidTree 4 := .split 1 49 node335 node335

private def node354 : MidTree 4 := .split 0 2 node41 node353

private def node355 : MidTree 4 := .split 3 41 node354 node229

private def node356 : MidTree 4 := .split 1 55 node335 node335

private def node357 : MidTree 4 := .split 0 2 node41 node356

private def node358 : MidTree 4 := .split 3 41 node357 node234

private def node359 : MidTree 4 := .split 1 52 node355 node358

private def node360 : MidTree 4 := .split 0 5 node359 node4

private def node361 : MidTree 4 := .split 3 37 node352 node360

private def node362 : MidTree 4 := .split 1 46 node344 node361

private def node363 : MidTree 4 := .split 0 11 node362 node4

private def node364 : MidTree 4 := .split 3 48 node95 node204

private def node365 : MidTree 4 := .split 3 48 node100 node209

private def node366 : MidTree 4 := .split 1 40 node364 node365

private def node367 : MidTree 4 := .split 0 5 node366 node4

private def node368 : MidTree 4 := .split 3 53 node43 node43

private def node369 : MidTree 4 := .split 1 37 node368 node368

private def node370 : MidTree 4 := .split 0 2 node41 node369

private def node371 : MidTree 4 := .split 3 55 node370 node204

private def node372 : MidTree 4 := .split 1 43 node368 node368

private def node373 : MidTree 4 := .split 0 2 node41 node372

private def node374 : MidTree 4 := .split 3 55 node373 node209

private def node375 : MidTree 4 := .split 1 40 node371 node374

private def node376 : MidTree 4 := .split 0 5 node375 node4

private def node377 : MidTree 4 := .split 3 51 node367 node376

private def node378 : MidTree 4 := .split 3 48 node122 node229

private def node379 : MidTree 4 := .split 3 48 node127 node234

private def node380 : MidTree 4 := .split 1 52 node378 node379

private def node381 : MidTree 4 := .split 0 5 node380 node4

private def node382 : MidTree 4 := .split 1 49 node368 node368

private def node383 : MidTree 4 := .split 0 2 node41 node382

private def node384 : MidTree 4 := .split 3 55 node383 node229

private def node385 : MidTree 4 := .split 1 55 node368 node368

private def node386 : MidTree 4 := .split 0 2 node41 node385

private def node387 : MidTree 4 := .split 3 55 node386 node234

private def node388 : MidTree 4 := .split 1 52 node384 node387

private def node389 : MidTree 4 := .split 0 5 node388 node4

private def node390 : MidTree 4 := .split 3 51 node381 node389

private def node391 : MidTree 4 := .split 1 46 node377 node390

private def node392 : MidTree 4 := .split 0 11 node391 node4

private def node393 : MidTree 4 := .split 3 44 node363 node392

private def node394 : MidTree 4 := .split 3 29 node325 node393

private def node395 : MidTree 4 := .endState node394

private def node396 : MidTree 4 := .split 2 30 node43 node43

private def node397 : MidTree 4 := .split 1 37 node396 node396

private def node398 : MidTree 4 := .split 0 2 node41 node397

private def node399 : MidTree 4 := .split 2 32 node398 node191

private def node400 : MidTree 4 := .split 1 43 node396 node396

private def node401 : MidTree 4 := .split 0 2 node41 node400

private def node402 : MidTree 4 := .split 2 32 node401 node196

private def node403 : MidTree 4 := .split 1 40 node399 node402

private def node404 : MidTree 4 := .split 0 5 node403 node4

private def node405 : MidTree 4 := .split 2 27 node183 node404

private def node406 : MidTree 4 := .askAt 1 7 ![.empty, node19, node25, .empty]

private def node407 : MidTree 4 := .endState node406

private def node408 : MidTree 4 := .askAt 1 0 ![.empty, node19, node27, node407]

private def node409 : MidTree 4 := .ask 0 ![.empty, node63, .empty, node31]

private def node410 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node31]

private def node411 : MidTree 4 := .split 1 31 node62 node410

private def node412 : MidTree 4 := .split 2 32 node409 node411

private def node413 : MidTree 4 := .split 2 32 node68 node68

private def node414 : MidTree 4 := .split 3 22 node412 node413

private def node415 : MidTree 4 := .split 1 40 node414 node410

private def node416 : MidTree 4 := .split 2 22 node408 node415

private def node417 : MidTree 4 := .endState node416

private def node418 : MidTree 4 := .ask 2 ![node417, .empty, node151, .empty]

private def node419 : MidTree 4 := .split 1 49 node396 node396

private def node420 : MidTree 4 := .split 0 2 node41 node419

private def node421 : MidTree 4 := .split 2 32 node420 node217

private def node422 : MidTree 4 := .split 1 55 node396 node396

private def node423 : MidTree 4 := .split 0 2 node41 node422

private def node424 : MidTree 4 := .split 2 32 node423 node222

private def node425 : MidTree 4 := .split 1 52 node421 node424

private def node426 : MidTree 4 := .split 0 5 node425 node4

private def node427 : MidTree 4 := .split 2 27 node418 node426

private def node428 : MidTree 4 := .split 1 46 node405 node427

private def node429 : MidTree 4 := .split 0 11 node428 node4

private def node430 : MidTree 4 := .split 2 40 node43 node43

private def node431 : MidTree 4 := .split 1 37 node430 node430

private def node432 : MidTree 4 := .split 0 2 node41 node431

private def node433 : MidTree 4 := .split 2 43 node432 node243

private def node434 : MidTree 4 := .split 1 43 node430 node430

private def node435 : MidTree 4 := .split 0 2 node41 node434

private def node436 : MidTree 4 := .split 2 43 node435 node246

private def node437 : MidTree 4 := .split 1 40 node433 node436

private def node438 : MidTree 4 := .split 0 5 node437 node4

private def node439 : MidTree 4 := .split 2 51 node43 node43

private def node440 : MidTree 4 := .split 1 37 node439 node439

private def node441 : MidTree 4 := .split 0 2 node41 node440

private def node442 : MidTree 4 := .split 2 56 node43 node43

private def node443 : MidTree 4 := .split 1 37 node442 node442

private def node444 : MidTree 4 := .split 0 2 node41 node443

private def node445 : MidTree 4 := .split 2 53 node441 node444

private def node446 : MidTree 4 := .split 1 43 node439 node439

private def node447 : MidTree 4 := .split 0 2 node41 node446

private def node448 : MidTree 4 := .split 1 43 node442 node442

private def node449 : MidTree 4 := .split 0 2 node41 node448

private def node450 : MidTree 4 := .split 2 53 node447 node449

private def node451 : MidTree 4 := .split 1 40 node445 node450

private def node452 : MidTree 4 := .split 0 5 node451 node4

private def node453 : MidTree 4 := .split 2 48 node438 node452

private def node454 : MidTree 4 := .split 1 49 node430 node430

private def node455 : MidTree 4 := .split 0 2 node41 node454

private def node456 : MidTree 4 := .split 2 43 node455 node261

private def node457 : MidTree 4 := .split 1 55 node430 node430

private def node458 : MidTree 4 := .split 0 2 node41 node457

private def node459 : MidTree 4 := .split 2 43 node458 node264

private def node460 : MidTree 4 := .split 1 52 node456 node459

private def node461 : MidTree 4 := .split 0 5 node460 node4

private def node462 : MidTree 4 := .split 1 49 node439 node439

private def node463 : MidTree 4 := .split 0 2 node41 node462

private def node464 : MidTree 4 := .split 1 49 node442 node442

private def node465 : MidTree 4 := .split 0 2 node41 node464

private def node466 : MidTree 4 := .split 2 53 node463 node465

private def node467 : MidTree 4 := .split 1 55 node439 node439

private def node468 : MidTree 4 := .split 0 2 node41 node467

private def node469 : MidTree 4 := .split 1 55 node442 node442

private def node470 : MidTree 4 := .split 0 2 node41 node469

private def node471 : MidTree 4 := .split 2 53 node468 node470

private def node472 : MidTree 4 := .split 1 52 node466 node471

private def node473 : MidTree 4 := .split 0 5 node472 node4

private def node474 : MidTree 4 := .split 2 48 node461 node473

private def node475 : MidTree 4 := .split 1 46 node453 node474

private def node476 : MidTree 4 := .split 0 11 node475 node4

private def node477 : MidTree 4 := .split 2 37 node429 node476

private def node478 : MidTree 4 := .endState node477

private def node479 : MidTree 4 := .askAt 2 11 ![node301, .empty, node395, node478]

private def node480 : MidTree 4 := .endState node479

private def node481 : MidTree 4 := .ask 29 ![.empty, node480, .empty, .empty]

private def node482 : MidTree 4 := .endState node481

private def node483 : MidTree 4 := .ask 22 ![.empty, .empty, node482, .empty]

private def node484 : MidTree 4 := .midState node483

private def node485 : MidTree 4 := .askAt 4 13 ![.empty, .empty, node287, node484]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (CenteredBox.full 29)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 29 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 29)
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
private theorem piece0 : checked node18 5 (some (2,![(0,21),(49,58),(0,58),(25,58)])) ![(22,22),(35,58),(0,58),(17,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node40 5 none ![(0,11),(35,46),(22,22),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node57 5 none ![(0,11),(35,46),(22,22),(28,37)] := by decide

private theorem piece3 : checked node58 5 none ![(0,11),(35,46),(22,22),(17,37)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece2 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece4 : checked node74 5 none ![(0,11),(47,58),(22,22),(17,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node86 5 none ![(0,11),(47,58),(22,22),(28,37)] := by decide

private theorem piece6 : checked node87 5 none ![(0,11),(47,58),(22,22),(17,37)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece5 (by decide) (by decide))

private theorem piece7 : checked node88 5 none ![(0,11),(35,58),(22,22),(17,37)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece8 : checked node4 5 none ![(12,23),(35,58),(22,22),(17,37)] := by decide

private theorem piece9 : checked node89 5 none ![(0,23),(35,58),(22,22),(17,37)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece8 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece10 : checked node103 5 none ![(0,11),(35,46),(22,22),(38,48)] := by decide

set_option maxHeartbeats 0 in
private theorem piece11 : checked node117 5 none ![(0,11),(35,46),(22,22),(49,58)] := by decide

private theorem piece12 : checked node118 5 none ![(0,11),(35,46),(22,22),(38,58)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node130 5 none ![(0,11),(47,58),(22,22),(38,48)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node142 5 none ![(0,11),(47,58),(22,22),(49,58)] := by decide

private theorem piece15 : checked node143 5 none ![(0,11),(47,58),(22,22),(38,58)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece14 (by decide) (by decide))

private theorem piece16 : checked node144 5 none ![(0,11),(35,58),(22,22),(38,58)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node4 5 none ![(12,23),(35,58),(22,22),(38,58)] := by decide

private theorem piece18 : checked node145 5 none ![(0,23),(35,58),(22,22),(38,58)] := splitPiece (transfer piece16 (by decide) (by decide)) (transfer piece17 (by decide) (by decide))

private theorem piece19 : checked node146 5 none ![(0,23),(35,58),(22,22),(17,58)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node147 5 (some (2,![(0,21),(49,58),(0,58),(25,58)])) ![(0,23),(35,58),(22,22),(17,58)] := endPiece (transfer piece19 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece21 : checked node152 5 none ![(0,11),(35,58),(0,14),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece22 : checked node181 5 none ![(12,23),(35,58),(0,14),(22,22)] := by decide

private theorem piece23 : checked node182 5 none ![(0,23),(35,58),(0,14),(22,22)] := splitPiece (transfer piece21 (by decide) (by decide)) (transfer piece22 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece24 : checked node184 5 none ![(0,23),(35,58),(15,29),(22,22)] := by decide

private theorem piece25 : checked node185 5 none ![(0,23),(35,58),(0,29),(22,22)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece26 : checked node199 5 none ![(0,11),(35,46),(30,37),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece27 : checked node212 5 none ![(0,11),(35,46),(38,44),(22,22)] := by decide

private theorem piece28 : checked node213 5 none ![(0,11),(35,46),(30,44),(22,22)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece29 : checked node225 5 none ![(0,11),(47,58),(30,37),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece30 : checked node237 5 none ![(0,11),(47,58),(38,44),(22,22)] := by decide

private theorem piece31 : checked node238 5 none ![(0,11),(47,58),(30,44),(22,22)] := splitPiece (transfer piece29 (by decide) (by decide)) (transfer piece30 (by decide) (by decide))

private theorem piece32 : checked node239 5 none ![(0,11),(35,58),(30,44),(22,22)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece33 : checked node4 5 none ![(12,23),(35,58),(30,44),(22,22)] := by decide

private theorem piece34 : checked node240 5 none ![(0,23),(35,58),(30,44),(22,22)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node249 5 none ![(0,11),(35,46),(45,51),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece36 : checked node258 5 none ![(0,11),(35,46),(52,58),(22,22)] := by decide

private theorem piece37 : checked node259 5 none ![(0,11),(35,46),(45,58),(22,22)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node267 5 none ![(0,11),(47,58),(45,51),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node275 5 none ![(0,11),(47,58),(52,58),(22,22)] := by decide

private theorem piece40 : checked node276 5 none ![(0,11),(47,58),(45,58),(22,22)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node277 5 none ![(0,11),(35,58),(45,58),(22,22)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node4 5 none ![(12,23),(35,58),(45,58),(22,22)] := by decide

private theorem piece43 : checked node278 5 none ![(0,23),(35,58),(45,58),(22,22)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node279 5 none ![(0,23),(35,58),(30,58),(22,22)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node280 5 none ![(0,23),(35,58),(0,58),(22,22)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node281 5 (some (2,![(0,21),(49,58),(0,58),(25,58)])) ![(0,23),(35,58),(0,58),(22,22)] := endPiece (transfer piece45 (by decide) (by decide))

private theorem piece47 : checked node282 6 none ![(0,19),(58,58),(0,57),(31,57)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · trivial
  · exact transfer piece20 (by decide) (by decide)
  · exact transfer piece46 (by decide) (by decide)

private theorem piece48 : checked node283 6 (some (0,![(0,17),(0,58),(1,51),(35,51)])) ![(0,19),(58,58),(0,57),(31,57)] := endPiece (transfer piece47 (by decide) (by decide))

private theorem piece49 : checked node284 7 none ![(0,15),(0,43),(11,43),(44,44)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece48 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece50 : checked node285 7 (some (0,![(0,15),(0,35),(15,39),(0,58)])) ![(0,15),(0,43),(11,43),(44,44)] := endPiece (transfer piece49 (by decide) (by decide))

private theorem piece51 : checked node286 8 none ![(0,11),(0,19),(23,29),(0,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece50 (by decide) (by decide)

private theorem piece52 : checked node287 8 (some (4,![(0,11),(0,19),(0,58),(0,58)])) ![(0,13),(0,25),(26,26),(0,58)] := midPiece (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node301 5 (some (2,![(0,21),(49,58),(25,58),(0,58)])) ![(22,22),(35,58),(17,58),(0,58)] := by decide

set_option maxHeartbeats 0 in
private theorem piece54 : checked node302 5 none ![(0,11),(35,58),(22,22),(0,14)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node322 5 none ![(12,23),(35,58),(22,22),(0,14)] := by decide

private theorem piece56 : checked node323 5 none ![(0,23),(35,58),(22,22),(0,14)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece57 : checked node324 5 none ![(0,23),(35,58),(22,22),(15,29)] := by decide

private theorem piece58 : checked node325 5 none ![(0,23),(35,58),(22,22),(0,29)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece59 : checked node334 5 none ![(0,11),(35,46),(22,22),(30,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece60 : checked node343 5 none ![(0,11),(35,46),(22,22),(38,44)] := by decide

private theorem piece61 : checked node344 5 none ![(0,11),(35,46),(22,22),(30,44)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece62 : checked node352 5 none ![(0,11),(47,58),(22,22),(30,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node360 5 none ![(0,11),(47,58),(22,22),(38,44)] := by decide

private theorem piece64 : checked node361 5 none ![(0,11),(47,58),(22,22),(30,44)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece63 (by decide) (by decide))

private theorem piece65 : checked node362 5 none ![(0,11),(35,58),(22,22),(30,44)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node4 5 none ![(12,23),(35,58),(22,22),(30,44)] := by decide

private theorem piece67 : checked node363 5 none ![(0,23),(35,58),(22,22),(30,44)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece68 : checked node367 5 none ![(0,11),(35,46),(22,22),(45,51)] := by decide

set_option maxHeartbeats 0 in
private theorem piece69 : checked node376 5 none ![(0,11),(35,46),(22,22),(52,58)] := by decide

private theorem piece70 : checked node377 5 none ![(0,11),(35,46),(22,22),(45,58)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece71 : checked node381 5 none ![(0,11),(47,58),(22,22),(45,51)] := by decide

set_option maxHeartbeats 0 in
private theorem piece72 : checked node389 5 none ![(0,11),(47,58),(22,22),(52,58)] := by decide

private theorem piece73 : checked node390 5 none ![(0,11),(47,58),(22,22),(45,58)] := splitPiece (transfer piece71 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem piece74 : checked node391 5 none ![(0,11),(35,58),(22,22),(45,58)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece73 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece75 : checked node4 5 none ![(12,23),(35,58),(22,22),(45,58)] := by decide

private theorem piece76 : checked node392 5 none ![(0,23),(35,58),(22,22),(45,58)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

private theorem piece77 : checked node393 5 none ![(0,23),(35,58),(22,22),(30,58)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

private theorem piece78 : checked node394 5 none ![(0,23),(35,58),(22,22),(0,58)] := splitPiece (transfer piece58 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node395 5 (some (2,![(0,21),(49,58),(25,58),(0,58)])) ![(0,23),(35,58),(22,22),(0,58)] := endPiece (transfer piece78 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece80 : checked node183 5 none ![(0,11),(35,46),(17,27),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece81 : checked node404 5 none ![(0,11),(35,46),(28,37),(22,22)] := by decide

private theorem piece82 : checked node405 5 none ![(0,11),(35,46),(17,37),(22,22)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece81 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece83 : checked node418 5 none ![(0,11),(47,58),(17,27),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece84 : checked node426 5 none ![(0,11),(47,58),(28,37),(22,22)] := by decide

private theorem piece85 : checked node427 5 none ![(0,11),(47,58),(17,37),(22,22)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node428 5 none ![(0,11),(35,58),(17,37),(22,22)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece87 : checked node4 5 none ![(12,23),(35,58),(17,37),(22,22)] := by decide

private theorem piece88 : checked node429 5 none ![(0,23),(35,58),(17,37),(22,22)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece89 : checked node438 5 none ![(0,11),(35,46),(38,48),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node452 5 none ![(0,11),(35,46),(49,58),(22,22)] := by decide

private theorem piece91 : checked node453 5 none ![(0,11),(35,46),(38,58),(22,22)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node461 5 none ![(0,11),(47,58),(38,48),(22,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece93 : checked node473 5 none ![(0,11),(47,58),(49,58),(22,22)] := by decide

private theorem piece94 : checked node474 5 none ![(0,11),(47,58),(38,58),(22,22)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node475 5 none ![(0,11),(35,58),(38,58),(22,22)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece96 : checked node4 5 none ![(12,23),(35,58),(38,58),(22,22)] := by decide

private theorem piece97 : checked node476 5 none ![(0,23),(35,58),(38,58),(22,22)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node477 5 none ![(0,23),(35,58),(17,58),(22,22)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node478 5 (some (2,![(0,21),(49,58),(25,58),(0,58)])) ![(0,23),(35,58),(17,58),(22,22)] := endPiece (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node479 6 none ![(0,19),(58,58),(31,57),(0,57)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece53 (by decide) (by decide)
  · trivial
  · exact transfer piece79 (by decide) (by decide)
  · exact transfer piece99 (by decide) (by decide)

private theorem piece101 : checked node480 6 (some (0,![(0,17),(0,58),(35,51),(1,51)])) ![(0,19),(58,58),(31,57),(0,57)] := endPiece (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node481 7 none ![(0,15),(0,43),(44,44),(11,43)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece101 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece103 : checked node482 7 (some (0,![(0,15),(0,35),(0,58),(15,39)])) ![(0,15),(0,43),(44,44),(11,43)] := endPiece (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node483 8 none ![(0,11),(0,19),(0,58),(23,29)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece103 (by decide) (by decide)
  · trivial

private theorem piece105 : checked node484 8 (some (4,![(0,11),(0,19),(0,58),(0,58)])) ![(0,13),(0,25),(0,58),(26,26)] := midPiece (transfer piece104 (by decide) (by decide))

private theorem piece106 : checked node485 9 none ![(0,7),(0,1),(0,58),(0,58)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece52 (by decide) (by decide)
  · exact transfer piece105 (by decide) (by decide)

private theorem dead : checked node485 9 none (contactCells 29 4 1) := transfer piece106 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 30), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 5) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 29),
    0 < lo g j i c → pos r (MetricCell.clip 29 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 5) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 29),
    hi g j i c < 58 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 29 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S)
    (s t : ℝ) (ls : 10 ≤ s) (lt : 10 ≤ t) (near : |s-t| ≤ 1)
    (zs : S.pos 0 s=0) (zt : S.pos 1 t=0)
    (u : ℝ) (nn : 0 ≤ u) (hs : ∀ i, 0<S.v i)
    (pay : ∀ i, S.v i ≤ u*(![9120,53160,29520,29520] : Fin 4 → ℝ) i) : 2*S.L ≤ u*128160 := by
  have lim := contact_metric_bound (by decide : 0<29) pos ordered (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi loTest hiTest
    4 1 (by decide) (by decide) node485 9 dead S h u nn hs
    (by intro g j i; have key := pay i
        fin_cases g <;> fin_cases j <;> fin_cases i <;>
          norm_num [theta,cost,cost0,cost1,cost2,cost3,cost4,cost5] at key ⊢ <;> linarith only [key])
    s t (by norm_num; linarith) (by norm_num; linarith) near zs zt
    (1) (by norm_num) (by norm_num)
    (by have key := pay 0; norm_num [pos] at key ⊢; linarith only [key,nn])
    (by have key := pay 1; norm_num [pos] at key ⊢; linarith only [key,nn])
  norm_num [pos] at lim; exact lim

end PeakContact760

end Patrolling
