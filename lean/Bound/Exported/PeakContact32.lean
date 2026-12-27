import Bound.ContactMetric

namespace Patrolling

namespace PeakContact32

def pos (i : Fin 1) (j : Fin 33) : ℕ :=
  (#[#[0,12,24,36,48,60,72,84,96,108,120,132,144,156,168,180,192,204,216,228,240,252,264,276,288,300,312,324,336,348,360,372,384]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[24,156,96,96]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64],
    #[25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[16,104,64,64]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64],
    #[17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[12,78,48,48]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[8,52,32,32]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost4 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6,39,24,24]][i.val]! : Array ℕ)[j.val]!

private def lo4 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61]][i.val]! : Array ℕ)[j.val]!

private def hi4 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost5 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[18,117,72,72]][i.val]! : Array ℕ)[j.val]!

private def lo5 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53]][i.val]! : Array ℕ)[j.val]!

private def hi5 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64],
    #[19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 5 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2],![cost0,cost3,cost1],![cost0,cost4,cost5],![cost0,cost5,cost4]]

private def lo : Fin 5 → Fin 3 → Fin 4 → MetricCell 32 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2],![lo0,lo3,lo1],![lo0,lo4,lo5],![lo0,lo5,lo4]]

private def hi : Fin 5 → Fin 3 → Fin 4 → MetricCell 32 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2],![hi0,hi3,hi1],![hi0,hi4,hi5],![hi0,hi5,hi4]]

private def angle (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 5 → ℝ := ![2/3,1/2,1/3,1/4,3/4]

private def node0 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .midState node0

private def node3 : MidTree 4 := .ask 21 ![.empty, .empty, node2, .empty]

private def node4 : MidTree 4 := .endState node3

private def node5 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, .empty]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 16 ![.empty, node6, .empty, .empty]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .ask 8 ![.empty, node4, node8, .empty]

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .ask 0 ![.empty, node1, .empty, node10]

private def node12 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node13 : MidTree 4 := .split 1 34 node0 node12

private def node14 : MidTree 4 := .split 3 28 node11 node13

private def node15 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node10]

private def node16 : MidTree 4 := .split 1 44 node14 node15

private def node17 : MidTree 4 := .midState node16

private def node18 : MidTree 4 := .ask 19 ![.empty, node1, .empty, .empty]

private def node19 : MidTree 4 := .endState node18

private def node20 : MidTree 4 := .askAt 1 11 ![.empty, node2, node19, .empty]

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .askAt 1 3 ![node17, .empty, .empty, node21]

private def node23 : MidTree 4 := .split 0 11 node22 node12

private def node24 : MidTree 4 := .ask 21 ![.empty, .empty, .empty, node2]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 8 ![.empty, node25, .empty, node8]

private def node27 : MidTree 4 := .endState node26

private def node28 : MidTree 4 := .ask 0 ![.empty, .empty, node27, node10]

private def node29 : MidTree 4 := .endState node28

private def node30 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, .empty]

private def node31 : MidTree 4 := .endState node30

private def node32 : MidTree 4 := .ask 18 ![.empty, node31, .empty, .empty]

private def node33 : MidTree 4 := .endState node32

private def node34 : MidTree 4 := .askAt 1 10 ![.empty, node2, node33, .empty]

private def node35 : MidTree 4 := .endState node34

private def node36 : MidTree 4 := .ask 2 ![node29, .empty, .empty, node35]

private def node37 : MidTree 4 := .split 0 11 node36 node12

private def node38 : MidTree 4 := .split 1 51 node23 node37

private def node39 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node40 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node41 : MidTree 4 := .split 0 4 node40 node12

private def node42 : MidTree 4 := .split 1 40 node41 node41

private def node43 : MidTree 4 := .split 3 43 node42 node42

private def node44 : MidTree 4 := .split 0 2 node39 node43

private def node45 : MidTree 4 := .split 3 43 node41 node41

private def node46 : MidTree 4 := .split 0 2 node39 node45

private def node47 : MidTree 4 := .split 1 42 node44 node46

private def node48 : MidTree 4 := .split 3 49 node42 node42

private def node49 : MidTree 4 := .split 0 2 node39 node48

private def node50 : MidTree 4 := .split 3 49 node41 node41

private def node51 : MidTree 4 := .split 0 2 node39 node50

private def node52 : MidTree 4 := .split 1 42 node49 node51

private def node53 : MidTree 4 := .split 3 46 node47 node52

private def node54 : MidTree 4 := .split 0 5 node53 node12

private def node55 : MidTree 4 := .split 1 48 node45 node45

private def node56 : MidTree 4 := .split 0 2 node39 node55

private def node57 : MidTree 4 := .split 1 48 node50 node50

private def node58 : MidTree 4 := .split 0 2 node39 node57

private def node59 : MidTree 4 := .split 3 46 node56 node58

private def node60 : MidTree 4 := .split 0 5 node59 node12

private def node61 : MidTree 4 := .split 1 45 node54 node60

private def node62 : MidTree 4 := .split 3 55 node42 node42

private def node63 : MidTree 4 := .split 0 2 node39 node62

private def node64 : MidTree 4 := .split 3 55 node41 node41

private def node65 : MidTree 4 := .split 0 2 node39 node64

private def node66 : MidTree 4 := .split 1 42 node63 node65

private def node67 : MidTree 4 := .split 3 61 node42 node42

private def node68 : MidTree 4 := .split 0 2 node39 node67

private def node69 : MidTree 4 := .split 3 61 node41 node41

private def node70 : MidTree 4 := .split 0 2 node39 node69

private def node71 : MidTree 4 := .split 1 42 node68 node70

private def node72 : MidTree 4 := .split 3 58 node66 node71

private def node73 : MidTree 4 := .split 0 5 node72 node12

private def node74 : MidTree 4 := .split 1 48 node64 node64

private def node75 : MidTree 4 := .split 0 2 node39 node74

private def node76 : MidTree 4 := .split 1 48 node69 node69

private def node77 : MidTree 4 := .split 0 2 node39 node76

private def node78 : MidTree 4 := .split 3 58 node75 node77

private def node79 : MidTree 4 := .split 0 5 node78 node12

private def node80 : MidTree 4 := .split 1 45 node73 node79

private def node81 : MidTree 4 := .split 3 52 node61 node80

private def node82 : MidTree 4 := .split 0 11 node81 node12

private def node83 : MidTree 4 := .split 1 53 node41 node41

private def node84 : MidTree 4 := .split 3 43 node83 node83

private def node85 : MidTree 4 := .split 0 2 node39 node84

private def node86 : MidTree 4 := .split 1 55 node85 node46

private def node87 : MidTree 4 := .split 3 49 node83 node83

private def node88 : MidTree 4 := .split 0 2 node39 node87

private def node89 : MidTree 4 := .split 1 55 node88 node51

private def node90 : MidTree 4 := .split 3 46 node86 node89

private def node91 : MidTree 4 := .split 0 5 node90 node12

private def node92 : MidTree 4 := .split 1 61 node45 node45

private def node93 : MidTree 4 := .split 0 2 node39 node92

private def node94 : MidTree 4 := .split 1 61 node50 node50

private def node95 : MidTree 4 := .split 0 2 node39 node94

private def node96 : MidTree 4 := .split 3 46 node93 node95

private def node97 : MidTree 4 := .split 0 5 node96 node12

private def node98 : MidTree 4 := .split 1 58 node91 node97

private def node99 : MidTree 4 := .split 3 55 node83 node83

private def node100 : MidTree 4 := .split 0 2 node39 node99

private def node101 : MidTree 4 := .split 1 55 node100 node65

private def node102 : MidTree 4 := .split 3 61 node83 node83

private def node103 : MidTree 4 := .split 0 2 node39 node102

private def node104 : MidTree 4 := .split 1 55 node103 node70

private def node105 : MidTree 4 := .split 3 58 node101 node104

private def node106 : MidTree 4 := .split 0 5 node105 node12

private def node107 : MidTree 4 := .split 1 61 node64 node64

private def node108 : MidTree 4 := .split 0 2 node39 node107

private def node109 : MidTree 4 := .split 1 61 node69 node69

private def node110 : MidTree 4 := .split 0 2 node39 node109

private def node111 : MidTree 4 := .split 3 58 node108 node110

private def node112 : MidTree 4 := .split 0 5 node111 node12

private def node113 : MidTree 4 := .split 1 58 node106 node112

private def node114 : MidTree 4 := .split 3 52 node98 node113

private def node115 : MidTree 4 := .split 0 11 node114 node12

private def node116 : MidTree 4 := .split 1 51 node82 node115

private def node117 : MidTree 4 := .split 3 40 node38 node116

private def node118 : MidTree 4 := .endState node117

private def node119 : MidTree 4 := .askAt 1 0 ![.empty, node2, node27, node10]

private def node120 : MidTree 4 := .endState node119

private def node121 : MidTree 4 := .askAt 1 10 ![.empty, node2, .empty, node33]

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .ask 2 ![node120, .empty, node122, .empty]

private def node124 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, .empty]

private def node125 : MidTree 4 := .split 1 33 node124 node12

private def node126 : MidTree 4 := .split 1 43 node125 node12

private def node127 : MidTree 4 := .midState node126

private def node128 : MidTree 4 := .askAt 2 19 ![.empty, node1, .empty, node127]

private def node129 : MidTree 4 := .split 3 24 node128 node12

private def node130 : MidTree 4 := .split 1 32 node0 node129

private def node131 : MidTree 4 := .endState node130

private def node132 : MidTree 4 := .split 1 38 node0 node12

private def node133 : MidTree 4 := .midState node132

private def node134 : MidTree 4 := .split 2 27 node1 node133

private def node135 : MidTree 4 := .split 1 32 node30 node12

private def node136 : MidTree 4 := .midState node135

private def node137 : MidTree 4 := .askAt 2 19 ![.empty, node134, node136, .empty]

private def node138 : MidTree 4 := .endState node137

private def node139 : MidTree 4 := .ask 11 ![.empty, node1, node131, node138]

private def node140 : MidTree 4 := .midState node139

private def node141 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node142 : MidTree 4 := .endState node141

private def node143 : MidTree 4 := .split 3 16 node7 node12

private def node144 : MidTree 4 := .split 0 18 node143 node143

private def node145 : MidTree 4 := .split 1 51 node144 node144

private def node146 : MidTree 4 := .split 3 24 node145 node12

private def node147 : MidTree 4 := .split 1 38 node0 node146

private def node148 : MidTree 4 := .endState node147

private def node149 : MidTree 4 := .split 2 15 node7 node12

private def node150 : MidTree 4 := .split 1 38 node0 node149

private def node151 : MidTree 4 := .endState node150

private def node152 : MidTree 4 := .askAt 1 8 ![node140, node142, node148, node151]

private def node153 : MidTree 4 := .split 0 11 node123 node152

private def node154 : MidTree 4 := .ask 2 ![node29, .empty, node122, .empty]

private def node155 : MidTree 4 := .midState node12

private def node156 : MidTree 4 := .split 3 31 node1 node155

private def node157 : MidTree 4 := .askAt 2 19 ![.empty, node156, .empty, node155]

private def node158 : MidTree 4 := .split 1 38 node0 node157

private def node159 : MidTree 4 := .endState node158

private def node160 : MidTree 4 := .split 1 33 node30 node12

private def node161 : MidTree 4 := .midState node160

private def node162 : MidTree 4 := .askAt 2 19 ![.empty, node134, node161, .empty]

private def node163 : MidTree 4 := .endState node162

private def node164 : MidTree 4 := .ask 11 ![.empty, node1, node159, node163]

private def node165 : MidTree 4 := .midState node164

private def node166 : MidTree 4 := .split 1 36 node30 node143

private def node167 : MidTree 4 := .split 0 18 node166 node166

private def node168 : MidTree 4 := .split 3 24 node167 node12

private def node169 : MidTree 4 := .split 1 55 node143 node143

private def node170 : MidTree 4 := .split 0 18 node169 node169

private def node171 : MidTree 4 := .split 3 24 node170 node12

private def node172 : MidTree 4 := .split 1 45 node168 node171

private def node173 : MidTree 4 := .endState node172

private def node174 : MidTree 4 := .split 1 45 node149 node149

private def node175 : MidTree 4 := .endState node174

private def node176 : MidTree 4 := .askAt 1 8 ![node165, .empty, node173, node175]

private def node177 : MidTree 4 := .split 0 11 node154 node176

private def node178 : MidTree 4 := .split 1 51 node153 node177

private def node179 : MidTree 4 := .split 1 38 node0 node28

private def node180 : MidTree 4 := .endState node179

private def node181 : MidTree 4 := .ask 2 ![node180, .empty, node122, .empty]

private def node182 : MidTree 4 := .split 0 11 node181 node12

private def node183 : MidTree 4 := .split 0 11 node154 node12

private def node184 : MidTree 4 := .split 1 51 node182 node183

private def node185 : MidTree 4 := .split 2 16 node178 node184

private def node186 : MidTree 4 := .split 2 34 node41 node41

private def node187 : MidTree 4 := .split 1 40 node186 node186

private def node188 : MidTree 4 := .split 0 2 node39 node187

private def node189 : MidTree 4 := .split 0 2 node39 node186

private def node190 : MidTree 4 := .split 1 42 node188 node189

private def node191 : MidTree 4 := .split 2 38 node41 node41

private def node192 : MidTree 4 := .split 1 40 node191 node191

private def node193 : MidTree 4 := .split 0 2 node39 node192

private def node194 : MidTree 4 := .split 0 2 node39 node191

private def node195 : MidTree 4 := .split 1 42 node193 node194

private def node196 : MidTree 4 := .split 2 36 node190 node195

private def node197 : MidTree 4 := .split 0 5 node196 node12

private def node198 : MidTree 4 := .split 1 48 node186 node186

private def node199 : MidTree 4 := .split 0 2 node39 node198

private def node200 : MidTree 4 := .split 1 48 node191 node191

private def node201 : MidTree 4 := .split 0 2 node39 node200

private def node202 : MidTree 4 := .split 2 36 node199 node201

private def node203 : MidTree 4 := .split 0 5 node202 node12

private def node204 : MidTree 4 := .split 1 45 node197 node203

private def node205 : MidTree 4 := .split 2 42 node41 node41

private def node206 : MidTree 4 := .split 1 40 node205 node205

private def node207 : MidTree 4 := .split 0 2 node39 node206

private def node208 : MidTree 4 := .split 0 2 node39 node205

private def node209 : MidTree 4 := .split 1 42 node207 node208

private def node210 : MidTree 4 := .split 2 46 node41 node41

private def node211 : MidTree 4 := .split 1 40 node210 node210

private def node212 : MidTree 4 := .split 0 2 node39 node211

private def node213 : MidTree 4 := .split 0 2 node39 node210

private def node214 : MidTree 4 := .split 1 42 node212 node213

private def node215 : MidTree 4 := .split 2 44 node209 node214

private def node216 : MidTree 4 := .split 0 5 node215 node12

private def node217 : MidTree 4 := .split 1 48 node205 node205

private def node218 : MidTree 4 := .split 0 2 node39 node217

private def node219 : MidTree 4 := .split 1 48 node210 node210

private def node220 : MidTree 4 := .split 0 2 node39 node219

private def node221 : MidTree 4 := .split 2 44 node218 node220

private def node222 : MidTree 4 := .split 0 5 node221 node12

private def node223 : MidTree 4 := .split 1 45 node216 node222

private def node224 : MidTree 4 := .split 2 40 node204 node223

private def node225 : MidTree 4 := .split 0 11 node224 node12

private def node226 : MidTree 4 := .split 1 53 node186 node186

private def node227 : MidTree 4 := .split 0 2 node39 node226

private def node228 : MidTree 4 := .split 1 55 node227 node189

private def node229 : MidTree 4 := .split 1 53 node191 node191

private def node230 : MidTree 4 := .split 0 2 node39 node229

private def node231 : MidTree 4 := .split 1 55 node230 node194

private def node232 : MidTree 4 := .split 2 36 node228 node231

private def node233 : MidTree 4 := .split 0 5 node232 node12

private def node234 : MidTree 4 := .split 1 61 node186 node186

private def node235 : MidTree 4 := .split 0 2 node39 node234

private def node236 : MidTree 4 := .split 1 61 node191 node191

private def node237 : MidTree 4 := .split 0 2 node39 node236

private def node238 : MidTree 4 := .split 2 36 node235 node237

private def node239 : MidTree 4 := .split 0 5 node238 node12

private def node240 : MidTree 4 := .split 1 58 node233 node239

private def node241 : MidTree 4 := .split 1 53 node205 node205

private def node242 : MidTree 4 := .split 0 2 node39 node241

private def node243 : MidTree 4 := .split 1 55 node242 node208

private def node244 : MidTree 4 := .split 1 53 node210 node210

private def node245 : MidTree 4 := .split 0 2 node39 node244

private def node246 : MidTree 4 := .split 1 55 node245 node213

private def node247 : MidTree 4 := .split 2 44 node243 node246

private def node248 : MidTree 4 := .split 0 5 node247 node12

private def node249 : MidTree 4 := .split 1 61 node205 node205

private def node250 : MidTree 4 := .split 0 2 node39 node249

private def node251 : MidTree 4 := .split 1 61 node210 node210

private def node252 : MidTree 4 := .split 0 2 node39 node251

private def node253 : MidTree 4 := .split 2 44 node250 node252

private def node254 : MidTree 4 := .split 0 5 node253 node12

private def node255 : MidTree 4 := .split 1 58 node248 node254

private def node256 : MidTree 4 := .split 2 40 node240 node255

private def node257 : MidTree 4 := .split 0 11 node256 node12

private def node258 : MidTree 4 := .split 1 51 node225 node257

private def node259 : MidTree 4 := .split 2 50 node41 node41

private def node260 : MidTree 4 := .split 1 40 node259 node259

private def node261 : MidTree 4 := .split 0 2 node39 node260

private def node262 : MidTree 4 := .split 0 2 node39 node259

private def node263 : MidTree 4 := .split 1 42 node261 node262

private def node264 : MidTree 4 := .split 2 54 node41 node41

private def node265 : MidTree 4 := .split 1 40 node264 node264

private def node266 : MidTree 4 := .split 0 2 node39 node265

private def node267 : MidTree 4 := .split 0 2 node39 node264

private def node268 : MidTree 4 := .split 1 42 node266 node267

private def node269 : MidTree 4 := .split 2 52 node263 node268

private def node270 : MidTree 4 := .split 0 5 node269 node12

private def node271 : MidTree 4 := .split 1 48 node259 node259

private def node272 : MidTree 4 := .split 0 2 node39 node271

private def node273 : MidTree 4 := .split 1 48 node264 node264

private def node274 : MidTree 4 := .split 0 2 node39 node273

private def node275 : MidTree 4 := .split 2 52 node272 node274

private def node276 : MidTree 4 := .split 0 5 node275 node12

private def node277 : MidTree 4 := .split 1 45 node270 node276

private def node278 : MidTree 4 := .split 2 58 node41 node41

private def node279 : MidTree 4 := .split 1 40 node278 node278

private def node280 : MidTree 4 := .split 0 2 node39 node279

private def node281 : MidTree 4 := .split 0 2 node39 node278

private def node282 : MidTree 4 := .split 1 42 node280 node281

private def node283 : MidTree 4 := .split 2 62 node41 node41

private def node284 : MidTree 4 := .split 1 40 node283 node283

private def node285 : MidTree 4 := .split 0 2 node39 node284

private def node286 : MidTree 4 := .split 0 2 node39 node283

private def node287 : MidTree 4 := .split 1 42 node285 node286

private def node288 : MidTree 4 := .split 2 60 node282 node287

private def node289 : MidTree 4 := .split 0 5 node288 node12

private def node290 : MidTree 4 := .split 1 48 node278 node278

private def node291 : MidTree 4 := .split 0 2 node39 node290

private def node292 : MidTree 4 := .split 1 48 node283 node283

private def node293 : MidTree 4 := .split 0 2 node39 node292

private def node294 : MidTree 4 := .split 2 60 node291 node293

private def node295 : MidTree 4 := .split 0 5 node294 node12

private def node296 : MidTree 4 := .split 1 45 node289 node295

private def node297 : MidTree 4 := .split 2 56 node277 node296

private def node298 : MidTree 4 := .split 0 11 node297 node12

private def node299 : MidTree 4 := .split 1 53 node259 node259

private def node300 : MidTree 4 := .split 0 2 node39 node299

private def node301 : MidTree 4 := .split 1 55 node300 node262

private def node302 : MidTree 4 := .split 1 53 node264 node264

private def node303 : MidTree 4 := .split 0 2 node39 node302

private def node304 : MidTree 4 := .split 1 55 node303 node267

private def node305 : MidTree 4 := .split 2 52 node301 node304

private def node306 : MidTree 4 := .split 0 5 node305 node12

private def node307 : MidTree 4 := .split 1 61 node259 node259

private def node308 : MidTree 4 := .split 0 2 node39 node307

private def node309 : MidTree 4 := .split 1 61 node264 node264

private def node310 : MidTree 4 := .split 0 2 node39 node309

private def node311 : MidTree 4 := .split 2 52 node308 node310

private def node312 : MidTree 4 := .split 0 5 node311 node12

private def node313 : MidTree 4 := .split 1 58 node306 node312

private def node314 : MidTree 4 := .split 1 53 node278 node278

private def node315 : MidTree 4 := .split 0 2 node39 node314

private def node316 : MidTree 4 := .split 1 55 node315 node281

private def node317 : MidTree 4 := .split 1 53 node283 node283

private def node318 : MidTree 4 := .split 0 2 node39 node317

private def node319 : MidTree 4 := .split 1 55 node318 node286

private def node320 : MidTree 4 := .split 2 60 node316 node319

private def node321 : MidTree 4 := .split 0 5 node320 node12

private def node322 : MidTree 4 := .split 1 61 node278 node278

private def node323 : MidTree 4 := .split 0 2 node39 node322

private def node324 : MidTree 4 := .split 1 61 node283 node283

private def node325 : MidTree 4 := .split 0 2 node39 node324

private def node326 : MidTree 4 := .split 2 60 node323 node325

private def node327 : MidTree 4 := .split 0 5 node326 node12

private def node328 : MidTree 4 := .split 1 58 node321 node327

private def node329 : MidTree 4 := .split 2 56 node313 node328

private def node330 : MidTree 4 := .split 0 11 node329 node12

private def node331 : MidTree 4 := .split 1 51 node298 node330

private def node332 : MidTree 4 := .split 2 48 node258 node331

private def node333 : MidTree 4 := .split 2 32 node185 node332

private def node334 : MidTree 4 := .endState node333

private def node335 : MidTree 4 := .ask 12 ![.empty, .empty, node118, node334]

private def node336 : MidTree 4 := .endState node335

private def node337 : MidTree 4 := .ask 32 ![.empty, node336, .empty, .empty]

private def node338 : MidTree 4 := .endState node337

private def node339 : MidTree 4 := .ask 24 ![.empty, .empty, .empty, node338]

private def node340 : MidTree 4 := .midState node339

private def node341 : MidTree 4 := .ask 2 ![node120, .empty, .empty, node35]

private def node342 : MidTree 4 := .split 3 27 node1 node133

private def node343 : MidTree 4 := .askAt 2 19 ![.empty, node342, .empty, node136]

private def node344 : MidTree 4 := .endState node343

private def node345 : MidTree 4 := .askAt 2 19 ![.empty, node1, node127, .empty]

private def node346 : MidTree 4 := .split 2 24 node345 node12

private def node347 : MidTree 4 := .split 1 32 node0 node346

private def node348 : MidTree 4 := .endState node347

private def node349 : MidTree 4 := .ask 11 ![.empty, node1, node344, node348]

private def node350 : MidTree 4 := .midState node349

private def node351 : MidTree 4 := .split 3 15 node7 node12

private def node352 : MidTree 4 := .split 1 38 node0 node351

private def node353 : MidTree 4 := .endState node352

private def node354 : MidTree 4 := .split 2 16 node7 node12

private def node355 : MidTree 4 := .split 0 18 node354 node354

private def node356 : MidTree 4 := .split 1 51 node355 node355

private def node357 : MidTree 4 := .split 2 24 node356 node12

private def node358 : MidTree 4 := .split 1 38 node0 node357

private def node359 : MidTree 4 := .endState node358

private def node360 : MidTree 4 := .askAt 1 8 ![node350, node142, node353, node359]

private def node361 : MidTree 4 := .split 0 11 node341 node360

private def node362 : MidTree 4 := .askAt 2 19 ![.empty, node342, .empty, node161]

private def node363 : MidTree 4 := .endState node362

private def node364 : MidTree 4 := .split 2 31 node1 node155

private def node365 : MidTree 4 := .askAt 2 19 ![.empty, node364, node155, .empty]

private def node366 : MidTree 4 := .split 1 38 node0 node365

private def node367 : MidTree 4 := .endState node366

private def node368 : MidTree 4 := .ask 11 ![.empty, node1, node363, node367]

private def node369 : MidTree 4 := .midState node368

private def node370 : MidTree 4 := .split 1 45 node351 node351

private def node371 : MidTree 4 := .endState node370

private def node372 : MidTree 4 := .split 1 36 node30 node354

private def node373 : MidTree 4 := .split 0 18 node372 node372

private def node374 : MidTree 4 := .split 2 24 node373 node12

private def node375 : MidTree 4 := .split 1 55 node354 node354

private def node376 : MidTree 4 := .split 0 18 node375 node375

private def node377 : MidTree 4 := .split 2 24 node376 node12

private def node378 : MidTree 4 := .split 1 45 node374 node377

private def node379 : MidTree 4 := .endState node378

private def node380 : MidTree 4 := .askAt 1 8 ![node369, .empty, node371, node379]

private def node381 : MidTree 4 := .split 0 11 node36 node380

private def node382 : MidTree 4 := .split 1 51 node361 node381

private def node383 : MidTree 4 := .ask 2 ![node180, .empty, .empty, node35]

private def node384 : MidTree 4 := .split 0 11 node383 node12

private def node385 : MidTree 4 := .split 1 51 node384 node37

private def node386 : MidTree 4 := .split 3 16 node382 node385

private def node387 : MidTree 4 := .split 3 34 node41 node41

private def node388 : MidTree 4 := .split 1 40 node387 node387

private def node389 : MidTree 4 := .split 0 2 node39 node388

private def node390 : MidTree 4 := .split 0 2 node39 node387

private def node391 : MidTree 4 := .split 1 42 node389 node390

private def node392 : MidTree 4 := .split 3 38 node41 node41

private def node393 : MidTree 4 := .split 1 40 node392 node392

private def node394 : MidTree 4 := .split 0 2 node39 node393

private def node395 : MidTree 4 := .split 0 2 node39 node392

private def node396 : MidTree 4 := .split 1 42 node394 node395

private def node397 : MidTree 4 := .split 3 36 node391 node396

private def node398 : MidTree 4 := .split 0 5 node397 node12

private def node399 : MidTree 4 := .split 1 48 node387 node387

private def node400 : MidTree 4 := .split 0 2 node39 node399

private def node401 : MidTree 4 := .split 1 48 node392 node392

private def node402 : MidTree 4 := .split 0 2 node39 node401

private def node403 : MidTree 4 := .split 3 36 node400 node402

private def node404 : MidTree 4 := .split 0 5 node403 node12

private def node405 : MidTree 4 := .split 1 45 node398 node404

private def node406 : MidTree 4 := .split 3 42 node41 node41

private def node407 : MidTree 4 := .split 1 40 node406 node406

private def node408 : MidTree 4 := .split 0 2 node39 node407

private def node409 : MidTree 4 := .split 0 2 node39 node406

private def node410 : MidTree 4 := .split 1 42 node408 node409

private def node411 : MidTree 4 := .split 3 46 node41 node41

private def node412 : MidTree 4 := .split 1 40 node411 node411

private def node413 : MidTree 4 := .split 0 2 node39 node412

private def node414 : MidTree 4 := .split 0 2 node39 node411

private def node415 : MidTree 4 := .split 1 42 node413 node414

private def node416 : MidTree 4 := .split 3 44 node410 node415

private def node417 : MidTree 4 := .split 0 5 node416 node12

private def node418 : MidTree 4 := .split 1 48 node406 node406

private def node419 : MidTree 4 := .split 0 2 node39 node418

private def node420 : MidTree 4 := .split 1 48 node411 node411

private def node421 : MidTree 4 := .split 0 2 node39 node420

private def node422 : MidTree 4 := .split 3 44 node419 node421

private def node423 : MidTree 4 := .split 0 5 node422 node12

private def node424 : MidTree 4 := .split 1 45 node417 node423

private def node425 : MidTree 4 := .split 3 40 node405 node424

private def node426 : MidTree 4 := .split 0 11 node425 node12

private def node427 : MidTree 4 := .split 1 53 node387 node387

private def node428 : MidTree 4 := .split 0 2 node39 node427

private def node429 : MidTree 4 := .split 1 55 node428 node390

private def node430 : MidTree 4 := .split 1 53 node392 node392

private def node431 : MidTree 4 := .split 0 2 node39 node430

private def node432 : MidTree 4 := .split 1 55 node431 node395

private def node433 : MidTree 4 := .split 3 36 node429 node432

private def node434 : MidTree 4 := .split 0 5 node433 node12

private def node435 : MidTree 4 := .split 1 61 node387 node387

private def node436 : MidTree 4 := .split 0 2 node39 node435

private def node437 : MidTree 4 := .split 1 61 node392 node392

private def node438 : MidTree 4 := .split 0 2 node39 node437

private def node439 : MidTree 4 := .split 3 36 node436 node438

private def node440 : MidTree 4 := .split 0 5 node439 node12

private def node441 : MidTree 4 := .split 1 58 node434 node440

private def node442 : MidTree 4 := .split 1 53 node406 node406

private def node443 : MidTree 4 := .split 0 2 node39 node442

private def node444 : MidTree 4 := .split 1 55 node443 node409

private def node445 : MidTree 4 := .split 1 53 node411 node411

private def node446 : MidTree 4 := .split 0 2 node39 node445

private def node447 : MidTree 4 := .split 1 55 node446 node414

private def node448 : MidTree 4 := .split 3 44 node444 node447

private def node449 : MidTree 4 := .split 0 5 node448 node12

private def node450 : MidTree 4 := .split 1 61 node406 node406

private def node451 : MidTree 4 := .split 0 2 node39 node450

private def node452 : MidTree 4 := .split 1 61 node411 node411

private def node453 : MidTree 4 := .split 0 2 node39 node452

private def node454 : MidTree 4 := .split 3 44 node451 node453

private def node455 : MidTree 4 := .split 0 5 node454 node12

private def node456 : MidTree 4 := .split 1 58 node449 node455

private def node457 : MidTree 4 := .split 3 40 node441 node456

private def node458 : MidTree 4 := .split 0 11 node457 node12

private def node459 : MidTree 4 := .split 1 51 node426 node458

private def node460 : MidTree 4 := .split 3 50 node41 node41

private def node461 : MidTree 4 := .split 1 40 node460 node460

private def node462 : MidTree 4 := .split 0 2 node39 node461

private def node463 : MidTree 4 := .split 0 2 node39 node460

private def node464 : MidTree 4 := .split 1 42 node462 node463

private def node465 : MidTree 4 := .split 3 54 node41 node41

private def node466 : MidTree 4 := .split 1 40 node465 node465

private def node467 : MidTree 4 := .split 0 2 node39 node466

private def node468 : MidTree 4 := .split 0 2 node39 node465

private def node469 : MidTree 4 := .split 1 42 node467 node468

private def node470 : MidTree 4 := .split 3 52 node464 node469

private def node471 : MidTree 4 := .split 0 5 node470 node12

private def node472 : MidTree 4 := .split 1 48 node460 node460

private def node473 : MidTree 4 := .split 0 2 node39 node472

private def node474 : MidTree 4 := .split 1 48 node465 node465

private def node475 : MidTree 4 := .split 0 2 node39 node474

private def node476 : MidTree 4 := .split 3 52 node473 node475

private def node477 : MidTree 4 := .split 0 5 node476 node12

private def node478 : MidTree 4 := .split 1 45 node471 node477

private def node479 : MidTree 4 := .split 3 58 node41 node41

private def node480 : MidTree 4 := .split 1 40 node479 node479

private def node481 : MidTree 4 := .split 0 2 node39 node480

private def node482 : MidTree 4 := .split 0 2 node39 node479

private def node483 : MidTree 4 := .split 1 42 node481 node482

private def node484 : MidTree 4 := .split 3 62 node41 node41

private def node485 : MidTree 4 := .split 1 40 node484 node484

private def node486 : MidTree 4 := .split 0 2 node39 node485

private def node487 : MidTree 4 := .split 0 2 node39 node484

private def node488 : MidTree 4 := .split 1 42 node486 node487

private def node489 : MidTree 4 := .split 3 60 node483 node488

private def node490 : MidTree 4 := .split 0 5 node489 node12

private def node491 : MidTree 4 := .split 1 48 node479 node479

private def node492 : MidTree 4 := .split 0 2 node39 node491

private def node493 : MidTree 4 := .split 1 48 node484 node484

private def node494 : MidTree 4 := .split 0 2 node39 node493

private def node495 : MidTree 4 := .split 3 60 node492 node494

private def node496 : MidTree 4 := .split 0 5 node495 node12

private def node497 : MidTree 4 := .split 1 45 node490 node496

private def node498 : MidTree 4 := .split 3 56 node478 node497

private def node499 : MidTree 4 := .split 0 11 node498 node12

private def node500 : MidTree 4 := .split 1 53 node460 node460

private def node501 : MidTree 4 := .split 0 2 node39 node500

private def node502 : MidTree 4 := .split 1 55 node501 node463

private def node503 : MidTree 4 := .split 1 53 node465 node465

private def node504 : MidTree 4 := .split 0 2 node39 node503

private def node505 : MidTree 4 := .split 1 55 node504 node468

private def node506 : MidTree 4 := .split 3 52 node502 node505

private def node507 : MidTree 4 := .split 0 5 node506 node12

private def node508 : MidTree 4 := .split 1 61 node460 node460

private def node509 : MidTree 4 := .split 0 2 node39 node508

private def node510 : MidTree 4 := .split 1 61 node465 node465

private def node511 : MidTree 4 := .split 0 2 node39 node510

private def node512 : MidTree 4 := .split 3 52 node509 node511

private def node513 : MidTree 4 := .split 0 5 node512 node12

private def node514 : MidTree 4 := .split 1 58 node507 node513

private def node515 : MidTree 4 := .split 1 53 node479 node479

private def node516 : MidTree 4 := .split 0 2 node39 node515

private def node517 : MidTree 4 := .split 1 55 node516 node482

private def node518 : MidTree 4 := .split 1 53 node484 node484

private def node519 : MidTree 4 := .split 0 2 node39 node518

private def node520 : MidTree 4 := .split 1 55 node519 node487

private def node521 : MidTree 4 := .split 3 60 node517 node520

private def node522 : MidTree 4 := .split 0 5 node521 node12

private def node523 : MidTree 4 := .split 1 61 node479 node479

private def node524 : MidTree 4 := .split 0 2 node39 node523

private def node525 : MidTree 4 := .split 1 61 node484 node484

private def node526 : MidTree 4 := .split 0 2 node39 node525

private def node527 : MidTree 4 := .split 3 60 node524 node526

private def node528 : MidTree 4 := .split 0 5 node527 node12

private def node529 : MidTree 4 := .split 1 58 node522 node528

private def node530 : MidTree 4 := .split 3 56 node514 node529

private def node531 : MidTree 4 := .split 0 11 node530 node12

private def node532 : MidTree 4 := .split 1 51 node499 node531

private def node533 : MidTree 4 := .split 3 48 node459 node532

private def node534 : MidTree 4 := .split 3 32 node386 node533

private def node535 : MidTree 4 := .endState node534

private def node536 : MidTree 4 := .ask 0 ![.empty, node1, node27, .empty]

private def node537 : MidTree 4 := .split 2 28 node536 node13

private def node538 : MidTree 4 := .ask 0 ![.empty, .empty, node27, .empty]

private def node539 : MidTree 4 := .split 1 44 node537 node538

private def node540 : MidTree 4 := .midState node539

private def node541 : MidTree 4 := .askAt 1 11 ![.empty, node2, .empty, node19]

private def node542 : MidTree 4 := .endState node541

private def node543 : MidTree 4 := .askAt 1 3 ![node540, .empty, node542, .empty]

private def node544 : MidTree 4 := .split 0 11 node543 node12

private def node545 : MidTree 4 := .split 1 51 node544 node183

private def node546 : MidTree 4 := .split 2 43 node42 node42

private def node547 : MidTree 4 := .split 0 2 node39 node546

private def node548 : MidTree 4 := .split 2 43 node41 node41

private def node549 : MidTree 4 := .split 0 2 node39 node548

private def node550 : MidTree 4 := .split 1 42 node547 node549

private def node551 : MidTree 4 := .split 2 49 node42 node42

private def node552 : MidTree 4 := .split 0 2 node39 node551

private def node553 : MidTree 4 := .split 2 49 node41 node41

private def node554 : MidTree 4 := .split 0 2 node39 node553

private def node555 : MidTree 4 := .split 1 42 node552 node554

private def node556 : MidTree 4 := .split 2 46 node550 node555

private def node557 : MidTree 4 := .split 0 5 node556 node12

private def node558 : MidTree 4 := .split 1 48 node548 node548

private def node559 : MidTree 4 := .split 0 2 node39 node558

private def node560 : MidTree 4 := .split 1 48 node553 node553

private def node561 : MidTree 4 := .split 0 2 node39 node560

private def node562 : MidTree 4 := .split 2 46 node559 node561

private def node563 : MidTree 4 := .split 0 5 node562 node12

private def node564 : MidTree 4 := .split 1 45 node557 node563

private def node565 : MidTree 4 := .split 2 55 node42 node42

private def node566 : MidTree 4 := .split 0 2 node39 node565

private def node567 : MidTree 4 := .split 2 55 node41 node41

private def node568 : MidTree 4 := .split 0 2 node39 node567

private def node569 : MidTree 4 := .split 1 42 node566 node568

private def node570 : MidTree 4 := .split 2 61 node42 node42

private def node571 : MidTree 4 := .split 0 2 node39 node570

private def node572 : MidTree 4 := .split 2 61 node41 node41

private def node573 : MidTree 4 := .split 0 2 node39 node572

private def node574 : MidTree 4 := .split 1 42 node571 node573

private def node575 : MidTree 4 := .split 2 58 node569 node574

private def node576 : MidTree 4 := .split 0 5 node575 node12

private def node577 : MidTree 4 := .split 1 48 node567 node567

private def node578 : MidTree 4 := .split 0 2 node39 node577

private def node579 : MidTree 4 := .split 1 48 node572 node572

private def node580 : MidTree 4 := .split 0 2 node39 node579

private def node581 : MidTree 4 := .split 2 58 node578 node580

private def node582 : MidTree 4 := .split 0 5 node581 node12

private def node583 : MidTree 4 := .split 1 45 node576 node582

private def node584 : MidTree 4 := .split 2 52 node564 node583

private def node585 : MidTree 4 := .split 0 11 node584 node12

private def node586 : MidTree 4 := .split 2 43 node83 node83

private def node587 : MidTree 4 := .split 0 2 node39 node586

private def node588 : MidTree 4 := .split 1 55 node587 node549

private def node589 : MidTree 4 := .split 2 49 node83 node83

private def node590 : MidTree 4 := .split 0 2 node39 node589

private def node591 : MidTree 4 := .split 1 55 node590 node554

private def node592 : MidTree 4 := .split 2 46 node588 node591

private def node593 : MidTree 4 := .split 0 5 node592 node12

private def node594 : MidTree 4 := .split 1 61 node548 node548

private def node595 : MidTree 4 := .split 0 2 node39 node594

private def node596 : MidTree 4 := .split 1 61 node553 node553

private def node597 : MidTree 4 := .split 0 2 node39 node596

private def node598 : MidTree 4 := .split 2 46 node595 node597

private def node599 : MidTree 4 := .split 0 5 node598 node12

private def node600 : MidTree 4 := .split 1 58 node593 node599

private def node601 : MidTree 4 := .split 2 55 node83 node83

private def node602 : MidTree 4 := .split 0 2 node39 node601

private def node603 : MidTree 4 := .split 1 55 node602 node568

private def node604 : MidTree 4 := .split 2 61 node83 node83

private def node605 : MidTree 4 := .split 0 2 node39 node604

private def node606 : MidTree 4 := .split 1 55 node605 node573

private def node607 : MidTree 4 := .split 2 58 node603 node606

private def node608 : MidTree 4 := .split 0 5 node607 node12

private def node609 : MidTree 4 := .split 1 61 node567 node567

private def node610 : MidTree 4 := .split 0 2 node39 node609

private def node611 : MidTree 4 := .split 1 61 node572 node572

private def node612 : MidTree 4 := .split 0 2 node39 node611

private def node613 : MidTree 4 := .split 2 58 node610 node612

private def node614 : MidTree 4 := .split 0 5 node613 node12

private def node615 : MidTree 4 := .split 1 58 node608 node614

private def node616 : MidTree 4 := .split 2 52 node600 node615

private def node617 : MidTree 4 := .split 0 11 node616 node12

private def node618 : MidTree 4 := .split 1 51 node585 node617

private def node619 : MidTree 4 := .split 2 40 node545 node618

private def node620 : MidTree 4 := .endState node619

private def node621 : MidTree 4 := .ask 12 ![.empty, .empty, node535, node620]

private def node622 : MidTree 4 := .endState node621

private def node623 : MidTree 4 := .ask 32 ![.empty, node622, .empty, .empty]

private def node624 : MidTree 4 := .endState node623

private def node625 : MidTree 4 := .ask 24 ![.empty, .empty, node624, .empty]

private def node626 : MidTree 4 := .midState node625

private def node627 : MidTree 4 := .askAt 4 14 ![.empty, .empty, node340, node626]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (CenteredBox.full 32)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 32 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 32)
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
private theorem piece0 : checked node38 5 none ![(0,23),(39,64),(24,24),(17,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node61 5 none ![(0,11),(39,51),(24,24),(41,52)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node80 5 none ![(0,11),(39,51),(24,24),(53,64)] := by decide

private theorem piece3 : checked node81 5 none ![(0,11),(39,51),(24,24),(41,64)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece2 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece4 : checked node12 5 none ![(12,23),(39,51),(24,24),(41,64)] := by decide

private theorem piece5 : checked node82 5 none ![(0,23),(39,51),(24,24),(41,64)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece4 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece6 : checked node98 5 none ![(0,11),(52,64),(24,24),(41,52)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node113 5 none ![(0,11),(52,64),(24,24),(53,64)] := by decide

private theorem piece8 : checked node114 5 none ![(0,11),(52,64),(24,24),(41,64)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece9 : checked node12 5 none ![(12,23),(52,64),(24,24),(41,64)] := by decide

private theorem piece10 : checked node115 5 none ![(0,23),(52,64),(24,24),(41,64)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node116 5 none ![(0,23),(39,64),(24,24),(41,64)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node117 5 none ![(0,23),(39,64),(24,24),(17,64)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

private theorem piece13 : checked node118 5 (some (0,![(0,23),(47,64),(0,64),(21,64)])) ![(0,23),(39,64),(24,24),(17,64)] := endPiece (transfer piece12 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece14 : checked node123 5 none ![(0,11),(39,51),(0,16),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node152 5 none ![(12,23),(39,51),(0,16),(24,24)] := by decide

private theorem piece16 : checked node153 5 none ![(0,23),(39,51),(0,16),(24,24)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node154 5 none ![(0,11),(52,64),(0,16),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node176 5 none ![(12,23),(52,64),(0,16),(24,24)] := by decide

private theorem piece19 : checked node177 5 none ![(0,23),(52,64),(0,16),(24,24)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node178 5 none ![(0,23),(39,64),(0,16),(24,24)] := splitPiece (transfer piece16 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece21 : checked node184 5 none ![(0,23),(39,64),(17,32),(24,24)] := by decide

private theorem piece22 : checked node185 5 none ![(0,23),(39,64),(0,32),(24,24)] := splitPiece (transfer piece20 (by decide) (by decide)) (transfer piece21 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece23 : checked node204 5 none ![(0,11),(39,51),(33,40),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece24 : checked node223 5 none ![(0,11),(39,51),(41,48),(24,24)] := by decide

private theorem piece25 : checked node224 5 none ![(0,11),(39,51),(33,48),(24,24)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece26 : checked node12 5 none ![(12,23),(39,51),(33,48),(24,24)] := by decide

private theorem piece27 : checked node225 5 none ![(0,23),(39,51),(33,48),(24,24)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece28 : checked node240 5 none ![(0,11),(52,64),(33,40),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node255 5 none ![(0,11),(52,64),(41,48),(24,24)] := by decide

private theorem piece30 : checked node256 5 none ![(0,11),(52,64),(33,48),(24,24)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node12 5 none ![(12,23),(52,64),(33,48),(24,24)] := by decide

private theorem piece32 : checked node257 5 none ![(0,23),(52,64),(33,48),(24,24)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece31 (by decide) (by decide))

private theorem piece33 : checked node258 5 none ![(0,23),(39,64),(33,48),(24,24)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece34 : checked node277 5 none ![(0,11),(39,51),(49,56),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece35 : checked node296 5 none ![(0,11),(39,51),(57,64),(24,24)] := by decide

private theorem piece36 : checked node297 5 none ![(0,11),(39,51),(49,64),(24,24)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece37 : checked node12 5 none ![(12,23),(39,51),(49,64),(24,24)] := by decide

private theorem piece38 : checked node298 5 none ![(0,23),(39,51),(49,64),(24,24)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece39 : checked node313 5 none ![(0,11),(52,64),(49,56),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece40 : checked node328 5 none ![(0,11),(52,64),(57,64),(24,24)] := by decide

private theorem piece41 : checked node329 5 none ![(0,11),(52,64),(49,64),(24,24)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node12 5 none ![(12,23),(52,64),(49,64),(24,24)] := by decide

private theorem piece43 : checked node330 5 none ![(0,23),(52,64),(49,64),(24,24)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece42 (by decide) (by decide))

private theorem piece44 : checked node331 5 none ![(0,23),(39,64),(49,64),(24,24)] := splitPiece (transfer piece38 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node332 5 none ![(0,23),(39,64),(33,64),(24,24)] := splitPiece (transfer piece33 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node333 5 none ![(0,23),(39,64),(0,64),(24,24)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece45 (by decide) (by decide))

private theorem piece47 : checked node334 5 (some (0,![(0,23),(47,64),(0,64),(21,64)])) ![(0,23),(39,64),(0,64),(24,24)] := endPiece (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node335 6 none ![(0,19),(64,64),(0,63),(33,63)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece13 (by decide) (by decide)
  · exact transfer piece47 (by decide) (by decide)

private theorem piece49 : checked node336 6 (some (0,![(0,19),(0,64),(0,59),(37,59)])) ![(0,19),(64,64),(0,63),(33,63)] := endPiece (transfer piece48 (by decide) (by decide))

private theorem piece50 : checked node337 7 none ![(0,15),(0,47),(9,47),(48,48)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece49 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece51 : checked node338 7 (some (0,![(0,15),(0,39),(13,43),(0,64)])) ![(0,15),(0,47),(9,47),(48,48)] := endPiece (transfer piece50 (by decide) (by decide))

private theorem piece52 : checked node339 8 none ![(0,11),(0,21),(25,31),(0,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece51 (by decide) (by decide)

private theorem piece53 : checked node340 8 (some (4,![(0,11),(0,21),(0,64),(0,64)])) ![(0,11),(0,27),(28,28),(0,64)] := midPiece (transfer piece52 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece54 : checked node341 5 none ![(0,11),(39,51),(24,24),(0,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node360 5 none ![(12,23),(39,51),(24,24),(0,16)] := by decide

private theorem piece56 : checked node361 5 none ![(0,23),(39,51),(24,24),(0,16)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece57 : checked node36 5 none ![(0,11),(52,64),(24,24),(0,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece58 : checked node380 5 none ![(12,23),(52,64),(24,24),(0,16)] := by decide

private theorem piece59 : checked node381 5 none ![(0,23),(52,64),(24,24),(0,16)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

private theorem piece60 : checked node382 5 none ![(0,23),(39,64),(24,24),(0,16)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece61 : checked node385 5 none ![(0,23),(39,64),(24,24),(17,32)] := by decide

private theorem piece62 : checked node386 5 none ![(0,23),(39,64),(24,24),(0,32)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece61 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece63 : checked node405 5 none ![(0,11),(39,51),(24,24),(33,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece64 : checked node424 5 none ![(0,11),(39,51),(24,24),(41,48)] := by decide

private theorem piece65 : checked node425 5 none ![(0,11),(39,51),(24,24),(33,48)] := splitPiece (transfer piece63 (by decide) (by decide)) (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node12 5 none ![(12,23),(39,51),(24,24),(33,48)] := by decide

private theorem piece67 : checked node426 5 none ![(0,23),(39,51),(24,24),(33,48)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece68 : checked node441 5 none ![(0,11),(52,64),(24,24),(33,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece69 : checked node456 5 none ![(0,11),(52,64),(24,24),(41,48)] := by decide

private theorem piece70 : checked node457 5 none ![(0,11),(52,64),(24,24),(33,48)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece69 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece71 : checked node12 5 none ![(12,23),(52,64),(24,24),(33,48)] := by decide

private theorem piece72 : checked node458 5 none ![(0,23),(52,64),(24,24),(33,48)] := splitPiece (transfer piece70 (by decide) (by decide)) (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node459 5 none ![(0,23),(39,64),(24,24),(33,48)] := splitPiece (transfer piece67 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece74 : checked node478 5 none ![(0,11),(39,51),(24,24),(49,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece75 : checked node497 5 none ![(0,11),(39,51),(24,24),(57,64)] := by decide

private theorem piece76 : checked node498 5 none ![(0,11),(39,51),(24,24),(49,64)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece77 : checked node12 5 none ![(12,23),(39,51),(24,24),(49,64)] := by decide

private theorem piece78 : checked node499 5 none ![(0,23),(39,51),(24,24),(49,64)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece79 : checked node514 5 none ![(0,11),(52,64),(24,24),(49,56)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node529 5 none ![(0,11),(52,64),(24,24),(57,64)] := by decide

private theorem piece81 : checked node530 5 none ![(0,11),(52,64),(24,24),(49,64)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node12 5 none ![(12,23),(52,64),(24,24),(49,64)] := by decide

private theorem piece83 : checked node531 5 none ![(0,23),(52,64),(24,24),(49,64)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

private theorem piece84 : checked node532 5 none ![(0,23),(39,64),(24,24),(49,64)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

private theorem piece85 : checked node533 5 none ![(0,23),(39,64),(24,24),(33,64)] := splitPiece (transfer piece73 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node534 5 none ![(0,23),(39,64),(24,24),(0,64)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

private theorem piece87 : checked node535 5 (some (0,![(0,23),(47,64),(21,64),(0,64)])) ![(0,23),(39,64),(24,24),(0,64)] := endPiece (transfer piece86 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece88 : checked node545 5 none ![(0,23),(39,64),(17,40),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece89 : checked node564 5 none ![(0,11),(39,51),(41,52),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node583 5 none ![(0,11),(39,51),(53,64),(24,24)] := by decide

private theorem piece91 : checked node584 5 none ![(0,11),(39,51),(41,64),(24,24)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node12 5 none ![(12,23),(39,51),(41,64),(24,24)] := by decide

private theorem piece93 : checked node585 5 none ![(0,23),(39,51),(41,64),(24,24)] := splitPiece (transfer piece91 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece94 : checked node600 5 none ![(0,11),(52,64),(41,52),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece95 : checked node615 5 none ![(0,11),(52,64),(53,64),(24,24)] := by decide

private theorem piece96 : checked node616 5 none ![(0,11),(52,64),(41,64),(24,24)] := splitPiece (transfer piece94 (by decide) (by decide)) (transfer piece95 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece97 : checked node12 5 none ![(12,23),(52,64),(41,64),(24,24)] := by decide

private theorem piece98 : checked node617 5 none ![(0,23),(52,64),(41,64),(24,24)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node618 5 none ![(0,23),(39,64),(41,64),(24,24)] := splitPiece (transfer piece93 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

private theorem piece100 : checked node619 5 none ![(0,23),(39,64),(17,64),(24,24)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece99 (by decide) (by decide))

private theorem piece101 : checked node620 5 (some (0,![(0,23),(47,64),(21,64),(0,64)])) ![(0,23),(39,64),(17,64),(24,24)] := endPiece (transfer piece100 (by decide) (by decide))

private theorem piece102 : checked node621 6 none ![(0,19),(64,64),(33,63),(0,63)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece87 (by decide) (by decide)
  · exact transfer piece101 (by decide) (by decide)

private theorem piece103 : checked node622 6 (some (0,![(0,19),(0,64),(37,59),(0,59)])) ![(0,19),(64,64),(33,63),(0,63)] := endPiece (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node623 7 none ![(0,15),(0,47),(48,48),(9,47)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece103 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece105 : checked node624 7 (some (0,![(0,15),(0,39),(0,64),(13,43)])) ![(0,15),(0,47),(48,48),(9,47)] := endPiece (transfer piece104 (by decide) (by decide))

private theorem piece106 : checked node625 8 none ![(0,11),(0,21),(0,64),(25,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece105 (by decide) (by decide)
  · trivial

private theorem piece107 : checked node626 8 (some (4,![(0,11),(0,21),(0,64),(0,64)])) ![(0,11),(0,27),(0,64),(28,28)] := midPiece (transfer piece106 (by decide) (by decide))

private theorem piece108 : checked node627 9 none ![(0,7),(0,1),(0,64),(0,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece53 (by decide) (by decide)
  · exact transfer piece107 (by decide) (by decide)

private theorem dead : checked node627 9 none (contactCells 32 4 1) := transfer piece108 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 33), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 5) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 32),
    0 < lo g j i c → pos r (MetricCell.clip 32 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 5) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 32),
    hi g j i c < 64 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 32 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S)
    (s t : ℝ) (ls : 10 ≤ s) (lt : 10 ≤ t) (near : |s-t| ≤ 1)
    (zs : S.pos 0 s=0) (zt : S.pos 1 t=0)
    (u : ℝ) (nn : 0 ≤ u) (hs : ∀ i, 0<S.v i)
    (pay : ∀ i, S.v i ≤ u*(![24,156,96,96] : Fin 4 → ℝ) i) : 2*S.L ≤ u*384 := by
  have lim := contact_metric_bound (by decide : 0<32) pos ordered (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi loTest hiTest
    4 1 (by decide) (by decide) node627 9 dead S h u nn hs
    (by intro g j i; have key := pay i
        fin_cases g <;> fin_cases j <;> fin_cases i <;>
          norm_num [theta,cost,cost0,cost1,cost2,cost3,cost4,cost5] at key ⊢ <;> linarith only [key])
    s t (by norm_num; linarith) (by norm_num; linarith) near zs zt
    (1) (by norm_num) (by norm_num)
    (by have key := pay 0; norm_num [pos] at key ⊢; linarith only [key,nn])
    (by have key := pay 1; norm_num [pos] at key ⊢; linarith only [key,nn])
  norm_num [pos] at lim; exact lim

end PeakContact32

end Patrolling
