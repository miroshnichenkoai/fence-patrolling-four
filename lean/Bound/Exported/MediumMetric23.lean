import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric23

private def cap : CenteredBox 4 := ![(1,45),(0,45),(1,46),(0,46)]

def pos (i : Fin 3) (j : Fin 24) : ℕ :=
  (#[#[0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45,48,51,54,57,60,63,66,69],
    #[0,0,0,0,0,0,6,6,9,9,11,12,12,14,15,15,17,18,19,19,20,22,24,24],
    #[0,0,0,0,0,0,84,84,108,120,140,144,168,180,192,204,224,228,248,251,276,288,308,312]][i.val]! : Array ℕ)[j.val]!

def cost0 (i : Fin 3) (j : Fin 4) : ℕ :=
  (#[#[9,18,18,24],
    #[3,6,6,9],
    #[36,84,84,108]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,0,0,0,0,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,31,31,33,33,37,37,39,39,41],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,23,23,23,23,27,27,31,31,33,33,35],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,23,23,23,23,27,27,31,31,33,33,35],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,15,15,19,19,19,19,19,19,21,21,25,25,29,29,31]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[11,11,11,11,11,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,39,39,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46,46,46,46,46,46,46],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,39,39,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46,46,46,46,46,46,46],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,33,33,33,33,39,39,41,41,41,41,43,43,43,43,45,45,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 3) (j : Fin 4) : ℕ :=
  (#[#[6,12,12,16],
    #[2,4,4,6],
    #[24,56,56,72]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,0,0,0,0,9,9,11,11,13,13,15,15,17,17,19,19,19,19,23,23,25,25,25,25,29,29,31,31,33,33,33,33,35,35,39,39,41,41,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,5,5,7,7,9,9,11,11,13,13,15,15,15,15,19,19,19,19,21,21,25,25,25,25,29,29,29,29,31,31,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,5,5,7,7,9,9,11,11,13,13,15,15,15,15,19,19,19,19,21,21,25,25,25,25,29,29,29,29,31,31,35,35,37,37,39],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,25,25,27,27,31,31,33,33,35]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[11,11,11,11,11,11,11,11,11,13,13,15,15,17,17,19,19,21,21,25,25,25,25,27,27,31,31,31,31,33,33,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46],
    #[11,11,11,11,11,13,13,15,15,17,17,19,19,21,21,25,25,25,25,29,29,31,31,31,31,35,35,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46,46,46],
    #[11,11,11,11,11,13,13,15,15,17,17,19,19,21,21,25,25,25,25,29,29,31,31,31,31,35,35,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46,46,46],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46,46,46,46,46,46,46]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 3) (j : Fin 4) : ℕ :=
  (#[#[3,6,6,8],
    #[1,2,2,3],
    #[12,28,28,36]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[0,0,0,0,0,0,0,0,0,0,0,0,11,11,11,11,15,15,15,15,19,19,19,19,21,21,25,25,27,27,27,27,31,31,31,31,35,35,35,35,39,39,41,41,43,43,43],
    #[0,0,0,0,0,0,0,0,0,0,0,0,9,9,11,11,11,11,15,15,17,17,17,17,19,19,23,23,23,23,25,25,29,29,29,29,31,31,31,31,35,35,39,39,41,41,41],
    #[0,0,0,0,0,0,0,0,0,0,0,0,9,9,11,11,11,11,15,15,17,17,17,17,19,19,23,23,23,23,25,25,29,29,29,29,31,31,31,31,35,35,39,39,41,41,41],
    #[0,0,0,0,0,0,0,0,0,0,0,0,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,31,31,33,33,37,37,39,39,41]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 47) : ℕ :=
  (#[#[11,11,11,11,11,11,11,11,11,11,11,15,15,15,15,19,19,19,19,23,23,25,25,25,25,27,27,31,31,31,31,35,35,35,35,39,39,39,39,41,41,43,43,46,46,46,46],
    #[11,11,11,11,11,11,11,11,11,13,13,17,17,17,17,19,19,23,23,25,25,25,25,29,29,31,31,31,31,35,35,39,39,39,39,41,41,41,41,43,43,46,46,46,46,46,46],
    #[11,11,11,11,11,11,11,11,11,13,13,17,17,17,17,19,19,23,23,25,25,25,25,29,29,31,31,31,31,35,35,39,39,39,39,41,41,41,41,43,43,46,46,46,46,46,46],
    #[11,11,11,11,11,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,39,39,41,41,41,41,43,43,45,45,46,46,46,46,46,46]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 3 → Fin 4 → ℕ := ![![cost0,cost1,cost2]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 23 → ℕ := ![![lo0,lo1,lo2]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 23 → ℕ := ![![hi0,hi1,hi2]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![2/3]

private def node0 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 17 ![.empty, .empty, node1, .empty]

private def node3 : MidTree 4 := .midState node2

private def node4 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node3]

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .ask 21 ![.empty, .empty, .empty, .empty]

private def node7 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node8 : MidTree 4 := .split 3 23 node6 node7

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 15 ![.empty, node9, .empty, node1]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 6 ![.empty, node5, node11, .empty]

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .endState node7

private def node15 : MidTree 4 := .split 3 30 node0 node7

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .ask 15 ![.empty, node16, .empty, node1]

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .ask 9 ![node13, node14, node18, .empty]

private def node20 : MidTree 4 := .ask 22 ![.empty, .empty, .empty, .empty]

private def node21 : MidTree 4 := .split 3 24 node20 node7

private def node22 : MidTree 4 := .midState node21

private def node23 : MidTree 4 := .midState node0

private def node24 : MidTree 4 := .split 3 23 node23 node14

private def node25 : MidTree 4 := .ask 6 ![.empty, node24, .empty, node23]

private def node26 : MidTree 4 := .endState node25

private def node27 : MidTree 4 := .ask 12 ![.empty, node22, node26, node23]

private def node28 : MidTree 4 := .endState node27

private def node29 : MidTree 4 := .split 0 26 node15 node15

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .ask 15 ![node28, node30, .empty, node1]

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .ask 6 ![.empty, node14, node32, .empty]

private def node34 : MidTree 4 := .split 0 18 node19 node33

private def node35 : MidTree 4 := .split 1 22 node34 node7

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, node36]

private def node38 : MidTree 4 := .endState node37

private def node39 : MidTree 4 := .midState node7

private def node40 : MidTree 4 := .split 3 23 node1 node39

private def node41 : MidTree 4 := .ask 17 ![.empty, .empty, node40, node39]

private def node42 : MidTree 4 := .endState node41

private def node43 : MidTree 4 := .split 3 23 node0 node7

private def node44 : MidTree 4 := .midState node43

private def node45 : MidTree 4 := .ask 11 ![.empty, node42, node44, node39]

private def node46 : MidTree 4 := .endState node45

private def node47 : MidTree 4 := .split 3 21 node0 node7

private def node48 : MidTree 4 := .endState node47

private def node49 : MidTree 4 := .ask 8 ![node46, .empty, node48, node14]

private def node50 : MidTree 4 := .endState node49

private def node51 : MidTree 4 := .ask 16 ![.empty, node50, node1, .empty]

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .ask 6 ![.empty, node5, node11, node52]

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .split 3 24 node6 node7

private def node56 : MidTree 4 := .endState node55

private def node57 : MidTree 4 := .ask 15 ![.empty, node56, .empty, node1]

private def node58 : MidTree 4 := .split 3 24 node0 node7

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .split 3 23 node20 node7

private def node61 : MidTree 4 := .midState node60

private def node62 : MidTree 4 := .ask 12 ![.empty, node61, node26, node23]

private def node63 : MidTree 4 := .endState node62

private def node64 : MidTree 4 := .endState node43

private def node65 : MidTree 4 := .ask 15 ![node63, node64, .empty, node1]

private def node66 : MidTree 4 := .endState node65

private def node67 : MidTree 4 := .ask 6 ![.empty, node59, node66, node1]

private def node68 : MidTree 4 := .split 0 18 node57 node67

private def node69 : MidTree 4 := .split 1 22 node68 node7

private def node70 : MidTree 4 := .endState node69

private def node71 : MidTree 4 := .ask 9 ![node54, node14, node70, .empty]

private def node72 : MidTree 4 := .endState node71

private def node73 : MidTree 4 := .ask 17 ![.empty, .empty, node38, node72]

private def node74 : MidTree 4 := .endState node20

private def node75 : MidTree 4 := .ask 16 ![.empty, .empty, node74, .empty]

private def node76 : MidTree 4 := .midState node75

private def node77 : MidTree 4 := .endState node6

private def node78 : MidTree 4 := .ask 12 ![node76, .empty, node77, .empty]

private def node79 : MidTree 4 := .midState node47

private def node80 : MidTree 4 := .ask 11 ![.empty, node42, node79, node39]

private def node81 : MidTree 4 := .endState node80

private def node82 : MidTree 4 := .split 3 15 node0 node7

private def node83 : MidTree 4 := .split 0 17 node82 node82

private def node84 : MidTree 4 := .endState node83

private def node85 : MidTree 4 := .ask 8 ![node81, .empty, node84, node14]

private def node86 : MidTree 4 := .endState node85

private def node87 : MidTree 4 := .ask 16 ![.empty, node86, node1, .empty]

private def node88 : MidTree 4 := .ask 8 ![.empty, .empty, node64, node14]

private def node89 : MidTree 4 := .endState node88

private def node90 : MidTree 4 := .ask 6 ![.empty, node14, .empty, .empty]

private def node91 : MidTree 4 := .midState node90

private def node92 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, node91]

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .ask 17 ![.empty, node89, node93, .empty]

private def node95 : MidTree 4 := .endState node94

private def node96 : MidTree 4 := .ask 14 ![node95, .empty, node77, .empty]

private def node97 : MidTree 4 := .endState node82

private def node98 : MidTree 4 := .ask 8 ![.empty, .empty, node97, node14]

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 14 ![node95, node99, node77, .empty]

private def node101 : MidTree 4 := .split 0 27 node2 node100

private def node102 : MidTree 4 := .split 2 32 node20 node101

private def node103 : MidTree 4 := .split 1 15 node96 node102

private def node104 : MidTree 4 := .split 0 25 node75 node103

private def node105 : MidTree 4 := .ask 8 ![node81, .empty, node97, node14]

private def node106 : MidTree 4 := .endState node105

private def node107 : MidTree 4 := .ask 16 ![.empty, node106, node1, .empty]

private def node108 : MidTree 4 := .ask 14 ![node95, node99, node1, .empty]

private def node109 : MidTree 4 := .split 0 27 node2 node108

private def node110 : MidTree 4 := .ask 8 ![.empty, .empty, node1, node14]

private def node111 : MidTree 4 := .midState node110

private def node112 : MidTree 4 := .ask 17 ![.empty, node111, node1, .empty]

private def node113 : MidTree 4 := .split 0 27 node112 node108

private def node114 : MidTree 4 := .split 1 21 node109 node113

private def node115 : MidTree 4 := .split 2 32 node20 node114

private def node116 : MidTree 4 := .split 0 25 node107 node115

private def node117 : MidTree 4 := .split 1 18 node104 node116

private def node118 : MidTree 4 := .split 2 29 node6 node117

private def node119 : MidTree 4 := .split 0 21 node87 node118

private def node120 : MidTree 4 := .split 2 38 node101 node101

private def node121 : MidTree 4 := .split 1 15 node96 node120

private def node122 : MidTree 4 := .split 0 25 node75 node121

private def node123 : MidTree 4 := .ask 14 ![node95, .empty, .empty, .empty]

private def node124 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, node14]

private def node125 : MidTree 4 := .endState node124

private def node126 : MidTree 4 := .ask 14 ![node95, node125, .empty, .empty]

private def node127 : MidTree 4 := .split 0 27 node2 node126

private def node128 : MidTree 4 := .split 2 44 node127 node127

private def node129 : MidTree 4 := .split 1 15 node123 node128

private def node130 : MidTree 4 := .split 0 25 node75 node129

private def node131 : MidTree 4 := .split 2 41 node122 node130

private def node132 : MidTree 4 := .midState node124

private def node133 : MidTree 4 := .ask 17 ![.empty, node132, node1, .empty]

private def node134 : MidTree 4 := .split 0 27 node133 node108

private def node135 : MidTree 4 := .split 1 21 node109 node134

private def node136 : MidTree 4 := .split 2 38 node135 node135

private def node137 : MidTree 4 := .split 0 25 node107 node136

private def node138 : MidTree 4 := .ask 8 ![node81, .empty, .empty, node14]

private def node139 : MidTree 4 := .endState node138

private def node140 : MidTree 4 := .ask 16 ![.empty, node139, node1, .empty]

private def node141 : MidTree 4 := .split 0 27 node133 node126

private def node142 : MidTree 4 := .split 2 44 node141 node141

private def node143 : MidTree 4 := .split 1 21 node128 node142

private def node144 : MidTree 4 := .split 0 25 node140 node143

private def node145 : MidTree 4 := .split 2 41 node137 node144

private def node146 : MidTree 4 := .split 1 18 node131 node145

private def node147 : MidTree 4 := .split 0 21 node87 node146

private def node148 : MidTree 4 := .split 2 35 node119 node147

private def node149 : MidTree 4 := .split 1 12 node78 node148

private def node150 : MidTree 4 := .split 0 29 node149 node108

private def node151 : MidTree 4 := .split 2 23 node0 node150

private def node152 : MidTree 4 := .endState node151

private def node153 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node152]

private def node154 : MidTree 4 := .endState node153

private def node155 : MidTree 4 := .ask 15 ![node63, node59, .empty, node1]

private def node156 : MidTree 4 := .endState node155

private def node157 : MidTree 4 := .ask 6 ![.empty, node14, node156, .empty]

private def node158 : MidTree 4 := .endState node157

private def node159 : MidTree 4 := .ask 17 ![.empty, node89, node93, node158]

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .split 3 22 node0 node7

private def node162 : MidTree 4 := .endState node161

private def node163 : MidTree 4 := .ask 8 ![node46, .empty, node162, node14]

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 16 ![.empty, node164, node1, .empty]

private def node166 : MidTree 4 := .split 0 21 node165 node110

private def node167 : MidTree 4 := .split 0 21 node165 node124

private def node168 : MidTree 4 := .split 2 35 node166 node167

private def node169 : MidTree 4 := .ask 8 ![node46, .empty, node64, node14]

private def node170 : MidTree 4 := .endState node169

private def node171 : MidTree 4 := .ask 16 ![.empty, node170, node48, node14]

private def node172 : MidTree 4 := .ask 8 ![.empty, .empty, node48, node14]

private def node173 : MidTree 4 := .split 0 21 node171 node172

private def node174 : MidTree 4 := .split 0 21 node171 node124

private def node175 : MidTree 4 := .split 2 35 node173 node174

private def node176 : MidTree 4 := .split 3 13 node168 node175

private def node177 : MidTree 4 := .split 0 29 node176 node172

private def node178 : MidTree 4 := .split 2 23 node0 node177

private def node179 : MidTree 4 := .endState node178

private def node180 : MidTree 4 := .ask 14 ![node160, node179, node1, .empty]

private def node181 : MidTree 4 := .endState node180

private def node182 : MidTree 4 := .ask 6 ![.empty, node154, .empty, node181]

private def node183 : MidTree 4 := .split 0 23 node73 node182

private def node184 : MidTree 4 := .split 2 23 node0 node183

private def node185 : MidTree 4 := .split 0 18 node82 node82

private def node186 : MidTree 4 := .endState node185

private def node187 : MidTree 4 := .ask 8 ![node81, .empty, node186, node14]

private def node188 : MidTree 4 := .endState node187

private def node189 : MidTree 4 := .ask 16 ![.empty, node188, node1, .empty]

private def node190 : MidTree 4 := .split 0 28 node2 node100

private def node191 : MidTree 4 := .ask 14 ![node95, node99, node74, .empty]

private def node192 : MidTree 4 := .split 0 28 node2 node191

private def node193 : MidTree 4 := .split 1 17 node190 node192

private def node194 : MidTree 4 := .split 2 32 node20 node193

private def node195 : MidTree 4 := .split 0 26 node75 node194

private def node196 : MidTree 4 := .split 1 15 node96 node195

private def node197 : MidTree 4 := .split 0 29 node196 node108

private def node198 : MidTree 4 := .split 2 29 node6 node197

private def node199 : MidTree 4 := .split 0 28 node2 node108

private def node200 : MidTree 4 := .split 0 28 node112 node108

private def node201 : MidTree 4 := .split 1 22 node199 node200

private def node202 : MidTree 4 := .split 2 32 node20 node201

private def node203 : MidTree 4 := .split 0 26 node107 node202

private def node204 : MidTree 4 := .split 1 26 node200 node200

private def node205 : MidTree 4 := .split 2 32 node20 node204

private def node206 : MidTree 4 := .split 0 26 node107 node205

private def node207 : MidTree 4 := .split 1 24 node203 node206

private def node208 : MidTree 4 := .split 0 29 node207 node108

private def node209 : MidTree 4 := .split 2 29 node6 node208

private def node210 : MidTree 4 := .split 1 19 node198 node209

private def node211 : MidTree 4 := .ask 14 ![.empty, node99, node1, .empty]

private def node212 : MidTree 4 := .split 0 34 node210 node211

private def node213 : MidTree 4 := .split 2 38 node193 node193

private def node214 : MidTree 4 := .split 0 26 node75 node213

private def node215 : MidTree 4 := .split 1 15 node96 node214

private def node216 : MidTree 4 := .split 0 28 node2 node126

private def node217 : MidTree 4 := .split 1 17 node216 node216

private def node218 : MidTree 4 := .split 2 44 node217 node217

private def node219 : MidTree 4 := .split 0 26 node75 node218

private def node220 : MidTree 4 := .split 1 15 node123 node219

private def node221 : MidTree 4 := .split 2 41 node215 node220

private def node222 : MidTree 4 := .split 0 29 node221 node108

private def node223 : MidTree 4 := .split 0 28 node133 node108

private def node224 : MidTree 4 := .split 1 22 node199 node223

private def node225 : MidTree 4 := .split 2 38 node224 node224

private def node226 : MidTree 4 := .split 0 26 node107 node225

private def node227 : MidTree 4 := .split 1 26 node223 node223

private def node228 : MidTree 4 := .split 2 38 node227 node227

private def node229 : MidTree 4 := .split 0 26 node107 node228

private def node230 : MidTree 4 := .split 1 24 node226 node229

private def node231 : MidTree 4 := .split 2 44 node216 node216

private def node232 : MidTree 4 := .split 0 28 node133 node126

private def node233 : MidTree 4 := .split 2 44 node232 node232

private def node234 : MidTree 4 := .split 1 22 node231 node233

private def node235 : MidTree 4 := .split 0 26 node140 node234

private def node236 : MidTree 4 := .split 1 26 node232 node232

private def node237 : MidTree 4 := .split 2 44 node236 node236

private def node238 : MidTree 4 := .split 0 26 node140 node237

private def node239 : MidTree 4 := .split 1 24 node235 node238

private def node240 : MidTree 4 := .split 2 41 node230 node239

private def node241 : MidTree 4 := .split 0 29 node240 node108

private def node242 : MidTree 4 := .split 1 19 node222 node241

private def node243 : MidTree 4 := .split 0 34 node242 node211

private def node244 : MidTree 4 := .split 2 35 node212 node243

private def node245 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node246 : MidTree 4 := .split 2 29 node0 node245

private def node247 : MidTree 4 := .split 1 37 node246 node246

private def node248 : MidTree 4 := .split 0 34 node247 node247

private def node249 : MidTree 4 := .split 2 35 node248 node245

private def node250 : MidTree 4 := .split 1 28 node244 node249

private def node251 : MidTree 4 := .split 0 23 node189 node250

private def node252 : MidTree 4 := .split 2 23 node0 node251

private def node253 : MidTree 4 := .endState node252

private def node254 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node253]

private def node255 : MidTree 4 := .split 1 22 node184 node254

private def node256 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node257 : MidTree 4 := .split 1 16 node256 node7

private def node258 : MidTree 4 := .ask 9 ![.empty, node14, node18, .empty]

private def node259 : MidTree 4 := .ask 15 ![node28, node16, .empty, node1]

private def node260 : MidTree 4 := .endState node259

private def node261 : MidTree 4 := .ask 6 ![.empty, node14, node260, .empty]

private def node262 : MidTree 4 := .split 0 18 node19 node261

private def node263 : MidTree 4 := .split 0 18 node19 node90

private def node264 : MidTree 4 := .split 2 27 node262 node263

private def node265 : MidTree 4 := .split 1 8 node264 node264

private def node266 : MidTree 4 := .split 0 12 node258 node265

private def node267 : MidTree 4 := .split 1 16 node266 node7

private def node268 : MidTree 4 := .split 2 18 node257 node267

private def node269 : MidTree 4 := .split 0 29 node15 node15

private def node270 : MidTree 4 := .endState node269

private def node271 : MidTree 4 := .ask 15 ![node28, node270, .empty, node1]

private def node272 : MidTree 4 := .endState node271

private def node273 : MidTree 4 := .ask 6 ![.empty, node14, node272, .empty]

private def node274 : MidTree 4 := .split 0 23 node268 node273

private def node275 : MidTree 4 := .endState node274

private def node276 : MidTree 4 := .ask 23 ![.empty, .empty, .empty, node275]

private def node277 : MidTree 4 := .split 2 23 node276 node183

private def node278 : MidTree 4 := .split 1 22 node277 node7

private def node279 : MidTree 4 := .split 3 23 node255 node278

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 23 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 23)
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
private theorem piece0 : checked node0 8 none ![(1,45),(0,22),(1,23),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node38 7 (some (0,![(1,27),(0,31),(15,46),(0,35)])) ![(1,29),(0,33),(34,34),(0,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node72 7 (some (0,![(1,27),(0,31),(15,46),(0,35)])) ![(1,29),(0,33),(13,46),(34,34)] := by decide

private theorem piece3 : checked node73 8 none ![(1,23),(0,22),(24,46),(0,23)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece4 : checked node0 6 none ![(13,45),(1,23),(1,23),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node78 6 none ![(13,29),(1,12),(24,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node87 6 none ![(13,21),(13,23),(24,35),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node6 6 none ![(22,29),(13,23),(24,29),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node104 6 none ![(22,29),(13,18),(30,35),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece9 : checked node116 6 none ![(22,29),(19,23),(30,35),(0,0)] := by decide

private theorem piece10 : checked node117 6 none ![(22,29),(13,23),(30,35),(0,0)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node118 6 none ![(22,29),(13,23),(24,35),(0,0)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node119 6 none ![(13,29),(13,23),(24,35),(0,0)] := splitPiece (transfer piece6 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node87 6 none ![(13,21),(13,23),(36,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece14 : checked node122 6 none ![(22,29),(13,18),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node130 6 none ![(22,29),(13,18),(42,46),(0,0)] := by decide

private theorem piece16 : checked node131 6 none ![(22,29),(13,18),(36,46),(0,0)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece17 : checked node107 6 none ![(22,25),(19,23),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece18 : checked node135 6 none ![(26,29),(19,23),(36,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece19 : checked node135 6 none ![(26,29),(19,23),(39,41),(0,0)] := by decide

private theorem piece20 : checked node136 6 none ![(26,29),(19,23),(36,41),(0,0)] := splitPiece (transfer piece18 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node137 6 none ![(22,29),(19,23),(36,41),(0,0)] := splitPiece (transfer piece17 (by decide) (by decide)) (transfer piece20 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece22 : checked node140 6 none ![(22,25),(19,23),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece23 : checked node128 6 none ![(26,29),(19,21),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece24 : checked node142 6 none ![(26,29),(22,23),(42,46),(0,0)] := by decide

private theorem piece25 : checked node143 6 none ![(26,29),(19,23),(42,46),(0,0)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node144 6 none ![(22,29),(19,23),(42,46),(0,0)] := splitPiece (transfer piece22 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

private theorem piece27 : checked node145 6 none ![(22,29),(19,23),(36,46),(0,0)] := splitPiece (transfer piece21 (by decide) (by decide)) (transfer piece26 (by decide) (by decide))

private theorem piece28 : checked node146 6 none ![(22,29),(13,23),(36,46),(0,0)] := splitPiece (transfer piece16 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node147 6 none ![(13,29),(13,23),(36,46),(0,0)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

private theorem piece30 : checked node148 6 none ![(13,29),(13,23),(24,46),(0,0)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

private theorem piece31 : checked node149 6 none ![(13,29),(1,23),(24,46),(0,0)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece30 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece32 : checked node108 6 none ![(30,45),(1,23),(24,46),(0,0)] := by decide

private theorem piece33 : checked node150 6 none ![(13,45),(1,23),(24,46),(0,0)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

private theorem piece34 : checked node151 6 none ![(13,45),(1,23),(1,46),(0,0)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node152 6 (some (0,![(15,45),(5,19),(5,46),(0,46)])) ![(13,45),(1,23),(1,46),(0,0)] := endPiece (transfer piece34 (by decide) (by decide))

private theorem piece36 : checked node153 7 none ![(19,45),(12,12),(13,46),(0,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece35 (by decide) (by decide)

private theorem piece37 : checked node154 7 (some (0,![(19,45),(0,31),(15,46),(0,35)])) ![(19,45),(12,12),(13,46),(0,41)] := endPiece (transfer piece36 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece38 : checked node160 6 (some (0,![(15,45),(0,41),(5,46),(1,23)])) ![(28,28),(0,45),(1,46),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece39 : checked node0 6 none ![(13,45),(28,28),(1,23),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece40 : checked node168 6 none ![(13,29),(28,28),(24,46),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece41 : checked node175 6 none ![(13,29),(28,28),(24,46),(14,27)] := by decide

private theorem piece42 : checked node176 6 none ![(13,29),(28,28),(24,46),(0,27)] := splitPiece (transfer piece40 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece43 : checked node172 6 none ![(30,45),(28,28),(24,46),(0,27)] := by decide

private theorem piece44 : checked node177 6 none ![(13,45),(28,28),(24,46),(0,27)] := splitPiece (transfer piece42 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node178 6 none ![(13,45),(28,28),(1,46),(0,27)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

private theorem piece46 : checked node179 6 (some (0,![(15,45),(0,41),(5,46),(1,23)])) ![(13,45),(28,28),(1,46),(0,27)] := endPiece (transfer piece45 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece47 : checked node1 6 (some (0,![(15,45),(0,41),(5,46),(1,23)])) ![(13,45),(0,45),(28,28),(0,27)] := by decide

private theorem piece48 : checked node180 7 none ![(19,45),(0,33),(13,46),(12,12)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece38 (by decide) (by decide)
  · exact transfer piece46 (by decide) (by decide)
  · exact transfer piece47 (by decide) (by decide)
  · trivial

private theorem piece49 : checked node181 7 (some (0,![(19,45),(0,31),(15,46),(0,35)])) ![(19,45),(0,33),(13,46),(12,12)] := endPiece (transfer piece48 (by decide) (by decide))

private theorem piece50 : checked node182 8 none ![(24,45),(0,22),(24,46),(0,23)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece37 (by decide) (by decide)
  · trivial
  · exact transfer piece49 (by decide) (by decide)

private theorem piece51 : checked node183 8 none ![(1,45),(0,22),(24,46),(0,23)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece50 (by decide) (by decide))

private theorem piece52 : checked node184 8 none ![(1,45),(0,22),(1,46),(0,23)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node0 7 none ![(1,45),(11,45),(1,23),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece54 : checked node189 7 none ![(1,23),(11,45),(24,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node6 7 none ![(24,34),(11,19),(24,29),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece56 : checked node196 7 none ![(24,29),(11,19),(30,35),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece57 : checked node108 7 none ![(30,34),(11,19),(30,35),(0,0)] := by decide

private theorem piece58 : checked node197 7 none ![(24,34),(11,19),(30,35),(0,0)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

private theorem piece59 : checked node198 7 none ![(24,34),(11,19),(24,35),(0,0)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece60 : checked node6 7 none ![(24,34),(20,28),(24,29),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece61 : checked node203 7 none ![(24,29),(20,24),(30,35),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece62 : checked node107 7 none ![(24,26),(25,28),(30,35),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece63 : checked node205 7 none ![(27,29),(25,28),(30,35),(0,0)] := by decide

private theorem piece64 : checked node206 7 none ![(24,29),(25,28),(30,35),(0,0)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece63 (by decide) (by decide))

private theorem piece65 : checked node207 7 none ![(24,29),(20,28),(30,35),(0,0)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece64 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece66 : checked node108 7 none ![(30,34),(20,28),(30,35),(0,0)] := by decide

private theorem piece67 : checked node208 7 none ![(24,34),(20,28),(30,35),(0,0)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node209 7 none ![(24,34),(20,28),(24,35),(0,0)] := splitPiece (transfer piece60 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

private theorem piece69 : checked node210 7 none ![(24,34),(11,28),(24,35),(0,0)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece68 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece70 : checked node211 7 none ![(35,45),(11,28),(24,35),(0,0)] := by decide

private theorem piece71 : checked node212 7 none ![(24,45),(11,28),(24,35),(0,0)] := splitPiece (transfer piece69 (by decide) (by decide)) (transfer piece70 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece72 : checked node96 7 none ![(24,29),(11,15),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece73 : checked node75 7 none ![(24,26),(16,19),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece74 : checked node193 7 none ![(27,29),(16,19),(36,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece75 : checked node193 7 none ![(27,29),(16,19),(39,41),(0,0)] := by decide

private theorem piece76 : checked node213 7 none ![(27,29),(16,19),(36,41),(0,0)] := splitPiece (transfer piece74 (by decide) (by decide)) (transfer piece75 (by decide) (by decide))

private theorem piece77 : checked node214 7 none ![(24,29),(16,19),(36,41),(0,0)] := splitPiece (transfer piece73 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

private theorem piece78 : checked node215 7 none ![(24,29),(11,19),(36,41),(0,0)] := splitPiece (transfer piece72 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece79 : checked node123 7 none ![(24,29),(11,15),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node75 7 none ![(24,26),(16,19),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece81 : checked node217 7 none ![(27,29),(16,19),(42,44),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece82 : checked node217 7 none ![(27,29),(16,19),(45,46),(0,0)] := by decide

private theorem piece83 : checked node218 7 none ![(27,29),(16,19),(42,46),(0,0)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

private theorem piece84 : checked node219 7 none ![(24,29),(16,19),(42,46),(0,0)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

private theorem piece85 : checked node220 7 none ![(24,29),(11,19),(42,46),(0,0)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node221 7 none ![(24,29),(11,19),(36,46),(0,0)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece87 : checked node108 7 none ![(30,34),(11,19),(36,46),(0,0)] := by decide

private theorem piece88 : checked node222 7 none ![(24,34),(11,19),(36,46),(0,0)] := splitPiece (transfer piece86 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece89 : checked node107 7 none ![(24,26),(20,24),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node224 7 none ![(27,29),(20,24),(36,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node224 7 none ![(27,29),(20,24),(39,41),(0,0)] := by decide

private theorem piece92 : checked node225 7 none ![(27,29),(20,24),(36,41),(0,0)] := splitPiece (transfer piece90 (by decide) (by decide)) (transfer piece91 (by decide) (by decide))

private theorem piece93 : checked node226 7 none ![(24,29),(20,24),(36,41),(0,0)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece92 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece94 : checked node107 7 none ![(24,26),(25,28),(36,41),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece95 : checked node227 7 none ![(27,29),(25,28),(36,38),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece96 : checked node227 7 none ![(27,29),(25,28),(39,41),(0,0)] := by decide

private theorem piece97 : checked node228 7 none ![(27,29),(25,28),(36,41),(0,0)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node229 7 none ![(24,29),(25,28),(36,41),(0,0)] := splitPiece (transfer piece94 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node230 7 none ![(24,29),(20,28),(36,41),(0,0)] := splitPiece (transfer piece93 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece100 : checked node140 7 none ![(24,26),(20,24),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece101 : checked node231 7 none ![(27,29),(20,22),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece102 : checked node233 7 none ![(27,29),(23,24),(42,46),(0,0)] := by decide

private theorem piece103 : checked node234 7 none ![(27,29),(20,24),(42,46),(0,0)] := splitPiece (transfer piece101 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node235 7 none ![(24,29),(20,24),(42,46),(0,0)] := splitPiece (transfer piece100 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece105 : checked node140 7 none ![(24,26),(25,28),(42,46),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece106 : checked node236 7 none ![(27,29),(25,28),(42,44),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece107 : checked node236 7 none ![(27,29),(25,28),(45,46),(0,0)] := by decide

private theorem piece108 : checked node237 7 none ![(27,29),(25,28),(42,46),(0,0)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece107 (by decide) (by decide))

private theorem piece109 : checked node238 7 none ![(24,29),(25,28),(42,46),(0,0)] := splitPiece (transfer piece105 (by decide) (by decide)) (transfer piece108 (by decide) (by decide))

private theorem piece110 : checked node239 7 none ![(24,29),(20,28),(42,46),(0,0)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece109 (by decide) (by decide))

private theorem piece111 : checked node240 7 none ![(24,29),(20,28),(36,46),(0,0)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece112 : checked node108 7 none ![(30,34),(20,28),(36,46),(0,0)] := by decide

private theorem piece113 : checked node241 7 none ![(24,34),(20,28),(36,46),(0,0)] := splitPiece (transfer piece111 (by decide) (by decide)) (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node242 7 none ![(24,34),(11,28),(36,46),(0,0)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece115 : checked node211 7 none ![(35,45),(11,28),(36,46),(0,0)] := by decide

private theorem piece116 : checked node243 7 none ![(24,45),(11,28),(36,46),(0,0)] := splitPiece (transfer piece114 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

private theorem piece117 : checked node244 7 none ![(24,45),(11,28),(24,46),(0,0)] := splitPiece (transfer piece71 (by decide) (by decide)) (transfer piece116 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece118 : checked node249 7 none ![(24,45),(29,45),(24,46),(0,0)] := by decide

private theorem piece119 : checked node250 7 none ![(24,45),(11,45),(24,46),(0,0)] := splitPiece (transfer piece117 (by decide) (by decide)) (transfer piece118 (by decide) (by decide))

private theorem piece120 : checked node251 7 none ![(1,45),(11,45),(24,46),(0,0)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece119 (by decide) (by decide))

private theorem piece121 : checked node252 7 none ![(1,45),(11,45),(1,46),(0,0)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

private theorem piece122 : checked node253 7 (some (0,![(1,45),(15,45),(1,46),(0,35)])) ![(1,45),(11,45),(1,46),(0,0)] := endPiece (transfer piece121 (by decide) (by decide))

private theorem piece123 : checked node254 8 none ![(1,45),(23,45),(1,46),(0,23)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece122 (by decide) (by decide)

private theorem piece124 : checked node255 8 none ![(1,45),(0,45),(1,46),(0,23)] := splitPiece (transfer piece52 (by decide) (by decide)) (transfer piece123 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece125 : checked node257 7 none ![(1,23),(0,33),(1,18),(46,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece126 : checked node258 7 none ![(1,12),(0,16),(19,39),(46,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece127 : checked node264 7 none ![(13,23),(0,8),(19,39),(46,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece128 : checked node264 7 none ![(13,23),(9,16),(19,39),(46,46)] := by decide

private theorem piece129 : checked node265 7 none ![(13,23),(0,16),(19,39),(46,46)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece128 (by decide) (by decide))

private theorem piece130 : checked node266 7 none ![(1,23),(0,16),(19,39),(46,46)] := splitPiece (transfer piece126 (by decide) (by decide)) (transfer piece129 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece131 : checked node7 7 none ![(1,23),(17,33),(19,39),(46,46)] := by decide

private theorem piece132 : checked node267 7 none ![(1,23),(0,33),(19,39),(46,46)] := splitPiece (transfer piece130 (by decide) (by decide)) (transfer piece131 (by decide) (by decide))

private theorem piece133 : checked node268 7 none ![(1,23),(0,33),(1,39),(46,46)] := splitPiece (transfer piece125 (by decide) (by decide)) (transfer piece132 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece134 : checked node273 7 none ![(24,45),(0,33),(1,39),(46,46)] := by decide

private theorem piece135 : checked node274 7 none ![(1,45),(0,33),(1,39),(46,46)] := splitPiece (transfer piece133 (by decide) (by decide)) (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node275 7 (some (0,![(1,45),(0,31),(1,31),(13,46)])) ![(1,45),(0,33),(1,39),(46,46)] := endPiece (transfer piece135 (by decide) (by decide))

private theorem piece137 : checked node276 8 none ![(1,45),(0,22),(1,23),(24,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece136 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece138 : checked node38 7 (some (0,![(1,27),(0,31),(15,46),(13,46)])) ![(1,29),(0,33),(34,34),(9,46)] := by decide

set_option maxHeartbeats 0 in
private theorem piece139 : checked node72 7 (some (0,![(1,27),(0,31),(15,46),(13,46)])) ![(1,29),(0,33),(13,46),(34,34)] := by decide

private theorem piece140 : checked node73 8 none ![(1,23),(0,22),(24,46),(24,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece138 (by decide) (by decide)
  · exact transfer piece139 (by decide) (by decide)

private theorem piece141 : checked node153 7 none ![(19,45),(12,12),(13,46),(9,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece35 (by decide) (by decide)

private theorem piece142 : checked node154 7 (some (0,![(19,45),(0,31),(15,46),(13,46)])) ![(19,45),(12,12),(13,46),(9,46)] := endPiece (transfer piece141 (by decide) (by decide))

private theorem piece143 : checked node181 7 (some (0,![(19,45),(0,31),(15,46),(13,46)])) ![(19,45),(0,33),(13,46),(12,12)] := endPiece (transfer piece48 (by decide) (by decide))

private theorem piece144 : checked node182 8 none ![(24,45),(0,22),(24,46),(24,46)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece142 (by decide) (by decide)
  · trivial
  · exact transfer piece143 (by decide) (by decide)

private theorem piece145 : checked node183 8 none ![(1,45),(0,22),(24,46),(24,46)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece144 (by decide) (by decide))

private theorem piece146 : checked node277 8 none ![(1,45),(0,22),(1,46),(24,46)] := splitPiece (transfer piece137 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece147 : checked node7 8 none ![(1,45),(23,45),(1,46),(24,46)] := by decide

private theorem piece148 : checked node278 8 none ![(1,45),(0,45),(1,46),(24,46)] := splitPiece (transfer piece146 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

private theorem piece149 : checked node279 8 none ![(1,45),(0,45),(1,46),(0,46)] := splitPiece (transfer piece124 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

private theorem dead : checked node279 8 none (cap) := transfer piece149 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 3, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 3) (i j : Fin 24), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 3) (c : MetricCell 23),
    0 < lo g j i c → pos r (MetricCell.clip 23 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 3) (c : MetricCell 23),
    hi g j i c < 46 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 23 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : Fin 3 → ℝ) (nn : ∀ j, 0 ≤ t j) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ ∑ j,t j*(cost0 j i:ℝ)) :
    2*L ≤ ∑ j,t j*(pos j (Fin.last 23):ℝ) := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<23) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node279 8 dead T (h.shift n0)
    t nn (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_three,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_three]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1,cost2,Fin.sum_univ_three] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem single {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![9,18,18,24] : Fin 4 → ℝ) i) : 2*L ≤ 69*t := by
  have h := bound w ![t,0,0] (by intro i; fin_cases i <;> simp [nn]) posV (by
    intro i; have key := pay i; fin_cases i <;> norm_num [cost0,Fin.sum_univ_three] at key ⊢ <;> exact key)
  norm_num [pos,Fin.sum_univ_three] at h; linarith only [h]

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(23/6:ℝ)*a ∨ U<(23/12:ℝ)*c ∨ U<(23/16:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := single w (2*U/69) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric23

end Patrolling
