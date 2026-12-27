import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredUpper

def pos (i : Fin 2) (j : Fin 12) : ℕ :=
  (#[#[0,16,24,32,36,40,44,48,52,60,68,84],
    #[0,16,24,32,40,40,48,48,56,64,72,88]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[16,16,16,36],
    #[16,16,16,40]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,1,1,3,3,3,3,5,5,5,5,7,7,9,9,13,13,17,17,21],
    #[0,0,1,1,1,1,3,3,3,3,5,5,5,5,7,7,9,9,13,13,17,17,21],
    #[0,0,1,1,1,1,3,3,3,3,5,5,5,5,7,7,9,9,13,13,17,17,21],
    #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,3,3,5,5,7,7,15]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,5,5,9,9,13,13,15,15,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[1,5,5,9,9,13,13,15,15,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[1,5,5,9,9,13,13,15,15,17,17,17,17,19,19,19,19,21,21,21,21,22,22],
    #[7,15,15,17,17,19,19,21,21,21,21,21,21,21,21,22,22,22,22,22,22,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,27],
    #[12,12,12,30]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,1,1,3,3,5,5,5,5,7,7,7,7,11,11,15,15,17,17,21],
    #[0,0,1,1,1,1,3,3,5,5,5,5,7,7,7,7,11,11,15,15,17,17,21],
    #[0,0,1,1,1,1,3,3,5,5,5,5,7,7,7,7,11,11,15,15,17,17,21],
    #[0,0,0,0,0,0,1,1,1,1,1,1,3,3,3,3,5,5,7,7,11,11,17]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,5,5,7,7,11,11,15,15,15,15,17,17,17,17,19,19,21,21,21,21,22,22],
    #[1,5,5,7,7,11,11,15,15,15,15,17,17,17,17,19,19,21,21,21,21,22,22],
    #[1,5,5,7,7,11,11,15,15,15,15,17,17,17,17,19,19,21,21,21,21,22,22],
    #[5,11,11,15,15,17,17,19,19,19,19,21,21,21,21,21,21,22,22,22,22,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[8,8,8,18],
    #[8,8,8,20]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,5,5,7,7,9,9,11,11,13,13,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,5,5,7,7,9,9,11,11,13,13,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,5,5,7,7,9,9,11,11,13,13,17,17,19,19,21],
    #[0,0,0,0,1,1,1,1,3,3,3,3,5,5,5,5,7,7,11,11,15,15,19]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,3,3,5,5,9,9,11,11,13,13,15,15,17,17,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,9,9,11,11,13,13,15,15,17,17,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,9,9,11,11,13,13,15,15,17,17,17,17,19,19,21,21,22,22],
    #[3,7,7,11,11,15,15,17,17,17,17,19,19,19,19,21,21,21,21,22,22,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost3 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[4,4,4,9],
    #[4,4,4,10]][i.val]! : Array ℕ)[j.val]!

private def lo3 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,7,7,11,11,11,11,15,15,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,7,7,7,7,11,11,11,11,15,15,17,17,19,19,21],
    #[0,0,1,1,3,3,5,5,7,7,7,7,11,11,11,11,15,15,17,17,19,19,21],
    #[0,0,1,1,1,1,3,3,5,5,5,5,7,7,7,7,11,11,15,15,17,17,21]][i.val]! : Array ℕ)[j.val]!

private def hi3 (i : Fin 4) (j : Fin 23) : ℕ :=
  (#[#[1,3,3,5,5,7,7,11,11,11,11,15,15,15,15,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,7,7,11,11,11,11,15,15,15,15,17,17,19,19,21,21,22,22],
    #[1,3,3,5,5,7,7,11,11,11,11,15,15,15,15,17,17,19,19,21,21,22,22],
    #[1,5,5,7,7,11,11,15,15,15,15,17,17,17,17,19,19,21,21,21,21,22,22]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 2 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost3],![cost0,cost2,cost2]]

private def lo : Fin 2 → Fin 3 → Fin 4 → MetricCell 11 → ℕ := ![![lo0,lo1,lo3],![lo0,lo2,lo2]]

private def hi : Fin 2 → Fin 3 → Fin 4 → MetricCell 11 → ℕ := ![![hi0,hi1,hi3],![hi0,hi2,hi2]]

private def angle (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 2 → ℝ := ![3/4,1/2]

private def node0 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .endState node0

private def node2 : MidTree 4 := .ask 9 ![.empty, .empty, node1, .empty]

private def node3 : MidTree 4 := .ask 10 ![.empty, .empty, node1, .empty]

private def node4 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node5 : MidTree 4 := .split 3 10 node0 node4

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .endState node4

private def node8 : MidTree 4 := .ask 10 ![.empty, .empty, node6, node7]

private def node9 : MidTree 4 := .split 3 9 node0 node4

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .ask 10 ![.empty, .empty, node10, .empty]

private def node12 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node7]

private def node13 : MidTree 4 := .split 1 16 node11 node12

private def node14 : MidTree 4 := .split 2 17 node0 node13

private def node15 : MidTree 4 := .split 1 16 node8 node12

private def node16 : MidTree 4 := .split 2 17 node0 node15

private def node17 : MidTree 4 := .split 3 5 node14 node16

private def node18 : MidTree 4 := .split 1 11 node8 node17

private def node19 : MidTree 4 := .split 2 11 node0 node18

private def node20 : MidTree 4 := .split 3 11 node19 node4

private def node21 : MidTree 4 := .endState node20

private def node22 : MidTree 4 := .split 0 16 node11 node12

private def node23 : MidTree 4 := .split 2 17 node0 node22

private def node24 : MidTree 4 := .split 0 16 node8 node12

private def node25 : MidTree 4 := .split 2 17 node0 node24

private def node26 : MidTree 4 := .split 3 5 node23 node25

private def node27 : MidTree 4 := .split 0 13 node8 node26

private def node28 : MidTree 4 := .split 2 11 node0 node27

private def node29 : MidTree 4 := .split 3 11 node28 node4

private def node30 : MidTree 4 := .endState node29

private def node31 : MidTree 4 := .split 3 11 node0 node4

private def node32 : MidTree 4 := .endState node31

private def node33 : MidTree 4 := .ask 8 ![node21, node30, node32, node7]

private def node34 : MidTree 4 := .endState node33

private def node35 : MidTree 4 := .split 3 7 node0 node4

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .ask 10 ![.empty, .empty, node36, .empty]

private def node38 : MidTree 4 := .split 3 8 node0 node4

private def node39 : MidTree 4 := .endState node38

private def node40 : MidTree 4 := .ask 10 ![.empty, .empty, node39, .empty]

private def node41 : MidTree 4 := .split 1 16 node40 node12

private def node42 : MidTree 4 := .split 3 3 node41 node15

private def node43 : MidTree 4 := .split 2 17 node0 node42

private def node44 : MidTree 4 := .split 1 12 node8 node43

private def node45 : MidTree 4 := .split 3 7 node44 node4

private def node46 : MidTree 4 := .endState node45

private def node47 : MidTree 4 := .ask 4 ![.empty, .empty, node6, node7]

private def node48 : MidTree 4 := .split 0 15 node8 node47

private def node49 : MidTree 4 := .split 3 7 node48 node4

private def node50 : MidTree 4 := .endState node49

private def node51 : MidTree 4 := .ask 8 ![node46, node50, node36, .empty]

private def node52 : MidTree 4 := .split 0 15 node37 node51

private def node53 : MidTree 4 := .split 3 4 node41 node15

private def node54 : MidTree 4 := .split 2 17 node0 node53

private def node55 : MidTree 4 := .split 1 12 node8 node54

private def node56 : MidTree 4 := .split 3 9 node55 node4

private def node57 : MidTree 4 := .endState node56

private def node58 : MidTree 4 := .split 3 9 node48 node4

private def node59 : MidTree 4 := .endState node58

private def node60 : MidTree 4 := .ask 8 ![node57, node59, node10, node7]

private def node61 : MidTree 4 := .split 0 15 node11 node60

private def node62 : MidTree 4 := .split 3 2 node52 node61

private def node63 : MidTree 4 := .split 2 17 node0 node62

private def node64 : MidTree 4 := .split 0 12 node11 node63

private def node65 : MidTree 4 := .split 1 12 node8 node17

private def node66 : MidTree 4 := .split 3 10 node65 node4

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .split 3 10 node48 node4

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 8 ![node67, node69, node6, node7]

private def node71 : MidTree 4 := .split 0 15 node8 node70

private def node72 : MidTree 4 := .split 3 8 node71 node4

private def node73 : MidTree 4 := .split 2 17 node0 node72

private def node74 : MidTree 4 := .split 0 12 node8 node73

private def node75 : MidTree 4 := .split 3 5 node64 node74

private def node76 : MidTree 4 := .split 2 11 node0 node75

private def node77 : MidTree 4 := .split 3 11 node76 node4

private def node78 : MidTree 4 := .midState node77

private def node79 : MidTree 4 := .ask 7 ![node34, node78, node32, node7]

private def node80 : MidTree 4 := .endState node79

private def node81 : MidTree 4 := .ask 10 ![.empty, .empty, node32, node7]

private def node82 : MidTree 4 := .midState node81

private def node83 : MidTree 4 := .askAt 1 6 ![node80, node82, node32, node7]

private def node84 : MidTree 4 := .endState node83

private def node85 : MidTree 4 := .midState node38

private def node86 : MidTree 4 := .midState node4

private def node87 : MidTree 4 := .askAt 1 9 ![.empty, .empty, node85, node86]

private def node88 : MidTree 4 := .split 0 10 node87 node8

private def node89 : MidTree 4 := .split 2 14 node0 node88

private def node90 : MidTree 4 := .split 3 9 node89 node4

private def node91 : MidTree 4 := .midState node90

private def node92 : MidTree 4 := .ask 5 ![node84, node91, node6, node7]

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .ask 4 ![node93, .empty, .empty, .empty]

private def node95 : MidTree 4 := .split 1 16 node3 node94

private def node96 : MidTree 4 := .split 2 17 node0 node95

private def node97 : MidTree 4 := .split 1 11 node2 node96

private def node98 : MidTree 4 := .split 2 11 node0 node97

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node99]

private def node101 : MidTree 4 := .endState node100

private def node102 : MidTree 4 := .ask 7 ![.empty, .empty, node32, node7]

private def node103 : MidTree 4 := .endState node102

private def node104 : MidTree 4 := .ask 7 ![node32, .empty, .empty, node1]

private def node105 : MidTree 4 := .endState node104

private def node106 : MidTree 4 := .ask 4 ![.empty, .empty, node32, node7]

private def node107 : MidTree 4 := .endState node106

private def node108 : MidTree 4 := .ask 8 ![.empty, node107, node32, node7]

private def node109 : MidTree 4 := .endState node108

private def node110 : MidTree 4 := .ask 1 ![node32, .empty, .empty, node1]

private def node111 : MidTree 4 := .split 3 13 node0 node4

private def node112 : MidTree 4 := .midState node111

private def node113 : MidTree 4 := .midState node0

private def node114 : MidTree 4 := .askAt 1 2 ![node112, .empty, .empty, node113]

private def node115 : MidTree 4 := .split 2 12 node110 node114

private def node116 : MidTree 4 := .split 0 8 node115 node4

private def node117 : MidTree 4 := .split 3 12 node0 node116

private def node118 : MidTree 4 := .midState node117

private def node119 : MidTree 4 := .midState node110

private def node120 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, node1]

private def node121 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .ask 1 ![node32, .empty, .empty, node122]

private def node124 : MidTree 4 := .split 2 6 node120 node123

private def node125 : MidTree 4 := .split 3 14 node0 node124

private def node126 : MidTree 4 := .split 0 2 node125 node4

private def node127 : MidTree 4 := .split 2 4 node120 node126

private def node128 : MidTree 4 := .endState node111

private def node129 : MidTree 4 := .ask 1 ![node128, .empty, .empty, .empty]

private def node130 : MidTree 4 := .split 2 6 node120 node129

private def node131 : MidTree 4 := .split 3 14 node0 node4

private def node132 : MidTree 4 := .endState node131

private def node133 : MidTree 4 := .ask 1 ![node132, .empty, .empty, .empty]

private def node134 : MidTree 4 := .split 2 6 node120 node133

private def node135 : MidTree 4 := .split 3 20 node130 node134

private def node136 : MidTree 4 := .split 0 2 node135 node4

private def node137 : MidTree 4 := .split 2 4 node120 node136

private def node138 : MidTree 4 := .split 3 17 node127 node137

private def node139 : MidTree 4 := .split 2 8 node138 node110

private def node140 : MidTree 4 := .split 3 11 node0 node139

private def node141 : MidTree 4 := .endState node140

private def node142 : MidTree 4 := .split 1 6 node120 node110

private def node143 : MidTree 4 := .split 1 6 node120 node129

private def node144 : MidTree 4 := .split 3 17 node142 node143

private def node145 : MidTree 4 := .split 1 10 node144 node110

private def node146 : MidTree 4 := .split 3 11 node0 node145

private def node147 : MidTree 4 := .endState node146

private def node148 : MidTree 4 := .ask 3 ![.empty, node141, node147, node1]

private def node149 : MidTree 4 := .split 2 7 node148 node110

private def node150 : MidTree 4 := .split 0 2 node149 node4

private def node151 : MidTree 4 := .split 3 12 node0 node4

private def node152 : MidTree 4 := .endState node151

private def node153 : MidTree 4 := .ask 1 ![node152, .empty, .empty, .empty]

private def node154 : MidTree 4 := .split 2 6 node120 node153

private def node155 : MidTree 4 := .split 3 16 node124 node154

private def node156 : MidTree 4 := .split 0 2 node155 node4

private def node157 : MidTree 4 := .split 2 4 node120 node156

private def node158 : MidTree 4 := .split 0 2 node130 node4

private def node159 : MidTree 4 := .split 2 4 node120 node158

private def node160 : MidTree 4 := .split 3 18 node157 node159

private def node161 : MidTree 4 := .split 2 8 node160 node110

private def node162 : MidTree 4 := .split 3 13 node0 node161

private def node163 : MidTree 4 := .endState node162

private def node164 : MidTree 4 := .split 3 18 node142 node143

private def node165 : MidTree 4 := .split 1 10 node164 node110

private def node166 : MidTree 4 := .split 3 13 node0 node165

private def node167 : MidTree 4 := .endState node166

private def node168 : MidTree 4 := .ask 3 ![.empty, node163, node167, node1]

private def node169 : MidTree 4 := .split 2 7 node168 node129

private def node170 : MidTree 4 := .split 0 2 node169 node4

private def node171 : MidTree 4 := .split 3 17 node150 node170

private def node172 : MidTree 4 := .split 2 10 node171 node110

private def node173 : MidTree 4 := .split 0 5 node172 node4

private def node174 : MidTree 4 := .split 0 10 node173 node4

private def node175 : MidTree 4 := .split 3 11 node0 node174

private def node176 : MidTree 4 := .midState node175

private def node177 : MidTree 4 := .split 2 6 node120 node110

private def node178 : MidTree 4 := .split 3 17 node177 node130

private def node179 : MidTree 4 := .split 0 5 node178 node4

private def node180 : MidTree 4 := .split 2 9 node179 node110

private def node181 : MidTree 4 := .split 0 10 node180 node4

private def node182 : MidTree 4 := .split 3 11 node0 node181

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .split 0 5 node142 node4

private def node185 : MidTree 4 := .split 1 11 node184 node110

private def node186 : MidTree 4 := .split 0 10 node185 node4

private def node187 : MidTree 4 := .split 3 11 node0 node186

private def node188 : MidTree 4 := .endState node187

private def node189 : MidTree 4 := .ask 3 ![node32, node183, node188, node1]

private def node190 : MidTree 4 := .endState node189

private def node191 : MidTree 4 := .ask 4 ![node32, node176, node190, node1]

private def node192 : MidTree 4 := .endState node191

private def node193 : MidTree 4 := .askAt 1 5 ![node32, node119, node192, node1]

private def node194 : MidTree 4 := .endState node193

private def node195 : MidTree 4 := .ask 6 ![node32, node118, node194, node1]

private def node196 : MidTree 4 := .endState node195

private def node197 : MidTree 4 := .ask 7 ![.empty, .empty, node196, .empty]

private def node198 : MidTree 4 := .ask 1 ![node7, .empty, .empty, .empty]

private def node199 : MidTree 4 := .split 1 5 node197 node198

private def node200 : MidTree 4 := .split 0 5 node199 node4

private def node201 : MidTree 4 := .split 1 10 node200 node198

private def node202 : MidTree 4 := .split 0 10 node201 node4

private def node203 : MidTree 4 := .endState node202

private def node204 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node203]

private def node205 : MidTree 4 := .endState node204

private def node206 : MidTree 4 := .ask 10 ![node109, .empty, node205, .empty]

private def node207 : MidTree 4 := .endState node206

private def node208 : MidTree 4 := .ask 3 ![node103, .empty, node105, node207]

private def node209 : MidTree 4 := .endState node208

private def node210 : MidTree 4 := .ask 9 ![.empty, .empty, node113, .empty]

private def node211 : MidTree 4 := .endState node210

private def node212 : MidTree 4 := .split 3 12 node0 node115

private def node213 : MidTree 4 := .split 0 9 node212 node151

private def node214 : MidTree 4 := .midState node213

private def node215 : MidTree 4 := .ask 6 ![node32, node214, node194, node1]

private def node216 : MidTree 4 := .endState node215

private def node217 : MidTree 4 := .ask 7 ![node7, .empty, node216, .empty]

private def node218 : MidTree 4 := .split 1 6 node217 node198

private def node219 : MidTree 4 := .split 0 8 node218 node4

private def node220 : MidTree 4 := .split 1 11 node219 node198

private def node221 : MidTree 4 := .endState node220

private def node222 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node221]

private def node223 : MidTree 4 := .endState node222

private def node224 : MidTree 4 := .ask 10 ![.empty, .empty, node223, .empty]

private def node225 : MidTree 4 := .endState node224

private def node226 : MidTree 4 := .split 0 7 node115 node4

private def node227 : MidTree 4 := .split 3 12 node0 node226

private def node228 : MidTree 4 := .midState node227

private def node229 : MidTree 4 := .ask 6 ![node32, node228, node194, node1]

private def node230 : MidTree 4 := .endState node229

private def node231 : MidTree 4 := .ask 7 ![.empty, .empty, node230, .empty]

private def node232 : MidTree 4 := .split 1 5 node231 node198

private def node233 : MidTree 4 := .split 0 3 node232 node4

private def node234 : MidTree 4 := .split 1 7 node233 node198

private def node235 : MidTree 4 := .split 0 6 node234 node4

private def node236 : MidTree 4 := .split 1 12 node235 node198

private def node237 : MidTree 4 := .endState node236

private def node238 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node237]

private def node239 : MidTree 4 := .endState node238

private def node240 : MidTree 4 := .ask 10 ![.empty, .empty, node239, .empty]

private def node241 : MidTree 4 := .endState node240

private def node242 : MidTree 4 := .ask 1 ![node101, .empty, .empty, .empty]

private def node243 : MidTree 4 := .midState node242

private def node244 : MidTree 4 := .ask 10 ![.empty, .empty, node223, node243]

private def node245 : MidTree 4 := .midState node244

private def node246 : MidTree 4 := .split 1 15 node241 node245

private def node247 : MidTree 4 := .split 2 16 node0 node88

private def node248 : MidTree 4 := .split 3 9 node247 node4

private def node249 : MidTree 4 := .midState node248

private def node250 : MidTree 4 := .ask 5 ![node84, node249, node6, node7]

private def node251 : MidTree 4 := .endState node250

private def node252 : MidTree 4 := .ask 4 ![node251, .empty, .empty, .empty]

private def node253 : MidTree 4 := .split 1 16 node3 node252

private def node254 : MidTree 4 := .split 2 20 node0 node253

private def node255 : MidTree 4 := .split 0 3 node254 node254

private def node256 : MidTree 4 := .split 3 8 node55 node4

private def node257 : MidTree 4 := .endState node256

private def node258 : MidTree 4 := .split 3 8 node48 node4

private def node259 : MidTree 4 := .endState node258

private def node260 : MidTree 4 := .ask 8 ![node257, node259, node39, node7]

private def node261 : MidTree 4 := .split 0 15 node40 node260

private def node262 : MidTree 4 := .split 2 18 node0 node261

private def node263 : MidTree 4 := .split 2 18 node0 node71

private def node264 : MidTree 4 := .split 3 4 node262 node263

private def node265 : MidTree 4 := .split 0 12 node8 node264

private def node266 : MidTree 4 := .split 2 14 node0 node265

private def node267 : MidTree 4 := .split 3 9 node266 node4

private def node268 : MidTree 4 := .midState node267

private def node269 : MidTree 4 := .ask 7 ![node34, node268, node6, node7]

private def node270 : MidTree 4 := .endState node269

private def node271 : MidTree 4 := .ask 6 ![node270, .empty, .empty, .empty]

private def node272 : MidTree 4 := .split 1 18 node255 node271

private def node273 : MidTree 4 := .askAt 1 9 ![.empty, .empty, node113, .empty]

private def node274 : MidTree 4 := .split 0 9 node273 node40

private def node275 : MidTree 4 := .midState node274

private def node276 : MidTree 4 := .askAt 1 4 ![node93, node275, .empty, .empty]

private def node277 : MidTree 4 := .split 0 5 node272 node276

private def node278 : MidTree 4 := .split 2 17 node0 node277

private def node279 : MidTree 4 := .split 1 14 node3 node278

private def node280 : MidTree 4 := .endState node279

private def node281 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node280]

private def node282 : MidTree 4 := .endState node281

private def node283 : MidTree 4 := .split 0 2 node246 node282

private def node284 : MidTree 4 := .split 1 13 node225 node283

private def node285 : MidTree 4 := .split 2 18 node1 node284

private def node286 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node287 : MidTree 4 := .split 1 15 node3 node286

private def node288 : MidTree 4 := .split 1 15 node3 node94

private def node289 : MidTree 4 := .split 0 2 node287 node288

private def node290 : MidTree 4 := .split 2 18 node0 node289

private def node291 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node292 : MidTree 4 := .split 2 18 node0 node291

private def node293 : MidTree 4 := .split 1 17 node290 node292

private def node294 : MidTree 4 := .midState node273

private def node295 : MidTree 4 := .askAt 1 4 ![node93, node294, .empty, .empty]

private def node296 : MidTree 4 := .split 0 6 node288 node295

private def node297 : MidTree 4 := .split 2 18 node0 node296

private def node298 : MidTree 4 := .split 3 4 node261 node71

private def node299 : MidTree 4 := .split 2 17 node0 node298

private def node300 : MidTree 4 := .split 0 12 node8 node299

private def node301 : MidTree 4 := .split 3 9 node300 node4

private def node302 : MidTree 4 := .split 2 12 node9 node301

private def node303 : MidTree 4 := .midState node302

private def node304 : MidTree 4 := .ask 7 ![node34, node303, node6, node7]

private def node305 : MidTree 4 := .endState node304

private def node306 : MidTree 4 := .ask 6 ![node305, .empty, node1, .empty]

private def node307 : MidTree 4 := .split 1 17 node297 node306

private def node308 : MidTree 4 := .split 0 4 node293 node307

private def node309 : MidTree 4 := .askAt 1 6 ![node80, node82, node6, node7]

private def node310 : MidTree 4 := .endState node309

private def node311 : MidTree 4 := .midState node35

private def node312 : MidTree 4 := .askAt 1 9 ![.empty, .empty, node311, node86]

private def node313 : MidTree 4 := .split 1 16 node37 node12

private def node314 : MidTree 4 := .split 2 20 node0 node313

private def node315 : MidTree 4 := .split 2 20 node0 node41

private def node316 : MidTree 4 := .split 3 2 node314 node315

private def node317 : MidTree 4 := .split 1 14 node40 node316

private def node318 : MidTree 4 := .split 2 18 node0 node317

private def node319 : MidTree 4 := .split 2 20 node0 node15

private def node320 : MidTree 4 := .split 3 7 node319 node4

private def node321 : MidTree 4 := .split 1 14 node8 node320

private def node322 : MidTree 4 := .split 2 18 node0 node321

private def node323 : MidTree 4 := .split 3 4 node318 node322

private def node324 : MidTree 4 := .split 1 10 node8 node323

private def node325 : MidTree 4 := .split 2 14 node0 node324

private def node326 : MidTree 4 := .split 3 9 node325 node4

private def node327 : MidTree 4 := .endState node326

private def node328 : MidTree 4 := .midState node8

private def node329 : MidTree 4 := .endState node40

private def node330 : MidTree 4 := .split 0 9 node328 node329

private def node331 : MidTree 4 := .endState node8

private def node332 : MidTree 4 := .split 0 9 node82 node331

private def node333 : MidTree 4 := .split 3 4 node330 node332

private def node334 : MidTree 4 := .split 2 14 node1 node333

private def node335 : MidTree 4 := .split 0 15 node37 node12

private def node336 : MidTree 4 := .split 0 15 node40 node12

private def node337 : MidTree 4 := .split 3 2 node335 node336

private def node338 : MidTree 4 := .split 2 18 node0 node337

private def node339 : MidTree 4 := .ask 4 ![.empty, .empty, node39, node7]

private def node340 : MidTree 4 := .split 0 17 node338 node339

private def node341 : MidTree 4 := .split 0 15 node8 node12

private def node342 : MidTree 4 := .split 3 7 node341 node4

private def node343 : MidTree 4 := .split 2 18 node0 node342

private def node344 : MidTree 4 := .split 0 17 node343 node47

private def node345 : MidTree 4 := .split 3 4 node340 node344

private def node346 : MidTree 4 := .split 2 14 node0 node345

private def node347 : MidTree 4 := .endState node346

private def node348 : MidTree 4 := .split 0 13 node334 node347

private def node349 : MidTree 4 := .split 3 9 node348 node7

private def node350 : MidTree 4 := .askAt 1 8 ![node327, node349, node10, node7]

private def node351 : MidTree 4 := .split 0 12 node312 node350

private def node352 : MidTree 4 := .split 2 14 node0 node351

private def node353 : MidTree 4 := .midState node352

private def node354 : MidTree 4 := .ask 5 ![node310, node353, node1, .empty]

private def node355 : MidTree 4 := .split 0 8 node308 node354

private def node356 : MidTree 4 := .split 2 14 node0 node355

private def node357 : MidTree 4 := .split 1 13 node3 node356

private def node358 : MidTree 4 := .endState node357

private def node359 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node358]

private def node360 : MidTree 4 := .endState node359

private def node361 : MidTree 4 := .split 0 4 node285 node360

private def node362 : MidTree 4 := .split 1 9 node211 node361

private def node363 : MidTree 4 := .split 2 13 node1 node362

private def node364 : MidTree 4 := .split 0 9 node312 node11

private def node365 : MidTree 4 := .split 2 17 node0 node364

private def node366 : MidTree 4 := .midState node5

private def node367 : MidTree 4 := .askAt 1 9 ![.empty, .empty, node366, node86]

private def node368 : MidTree 4 := .split 0 9 node367 node8

private def node369 : MidTree 4 := .split 2 17 node0 node368

private def node370 : MidTree 4 := .split 3 5 node365 node369

private def node371 : MidTree 4 := .split 2 20 node0 node13

private def node372 : MidTree 4 := .split 3 2 node314 node371

private def node373 : MidTree 4 := .split 1 14 node11 node372

private def node374 : MidTree 4 := .split 2 18 node0 node373

private def node375 : MidTree 4 := .split 3 8 node319 node4

private def node376 : MidTree 4 := .split 1 14 node8 node375

private def node377 : MidTree 4 := .split 2 18 node0 node376

private def node378 : MidTree 4 := .split 3 5 node374 node377

private def node379 : MidTree 4 := .split 1 10 node8 node378

private def node380 : MidTree 4 := .split 2 13 node0 node379

private def node381 : MidTree 4 := .split 3 10 node380 node4

private def node382 : MidTree 4 := .endState node381

private def node383 : MidTree 4 := .split 0 16 node37 node12

private def node384 : MidTree 4 := .split 3 2 node383 node22

private def node385 : MidTree 4 := .split 0 18 node384 node12

private def node386 : MidTree 4 := .split 2 18 node0 node385

private def node387 : MidTree 4 := .split 3 8 node24 node4

private def node388 : MidTree 4 := .split 0 18 node387 node12

private def node389 : MidTree 4 := .split 2 18 node0 node388

private def node390 : MidTree 4 := .split 3 5 node386 node389

private def node391 : MidTree 4 := .split 0 14 node8 node390

private def node392 : MidTree 4 := .split 2 13 node0 node391

private def node393 : MidTree 4 := .split 3 10 node392 node4

private def node394 : MidTree 4 := .endState node393

private def node395 : MidTree 4 := .ask 8 ![node382, node394, node6, node7]

private def node396 : MidTree 4 := .split 0 13 node370 node395

private def node397 : MidTree 4 := .split 2 11 node0 node396

private def node398 : MidTree 4 := .midState node397

private def node399 : MidTree 4 := .split 0 12 node35 node35

private def node400 : MidTree 4 := .split 1 11 node399 node399

private def node401 : MidTree 4 := .endState node400

private def node402 : MidTree 4 := .ask 5 ![node84, node398, node401, node7]

private def node403 : MidTree 4 := .endState node402

private def node404 : MidTree 4 := .split 0 8 node363 node403

private def node405 : MidTree 4 := .askAt 1 1 ![node101, node209, .empty, node404]

private def node406 : MidTree 4 := .endState node110

private def node407 : MidTree 4 := .split 0 3 node288 node288

private def node408 : MidTree 4 := .split 1 17 node407 node271

private def node409 : MidTree 4 := .split 2 17 node0 node408

private def node410 : MidTree 4 := .split 1 12 node2 node409

private def node411 : MidTree 4 := .split 2 11 node0 node410

private def node412 : MidTree 4 := .endState node411

private def node413 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node412]

private def node414 : MidTree 4 := .endState node413

private def node415 : MidTree 4 := .ask 3 ![node32, node105, .empty, node1]

private def node416 : MidTree 4 := .endState node415

private def node417 : MidTree 4 := .ask 1 ![node414, .empty, node416, .empty]

private def node418 : MidTree 4 := .endState node417

private def node419 : MidTree 4 := .ask 8 ![node107, .empty, node406, node418]

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .split 1 6 node197 node198

private def node422 : MidTree 4 := .split 0 5 node421 node4

private def node423 : MidTree 4 := .split 1 11 node422 node198

private def node424 : MidTree 4 := .split 0 10 node423 node4

private def node425 : MidTree 4 := .endState node424

private def node426 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node425]

private def node427 : MidTree 4 := .endState node426

private def node428 : MidTree 4 := .ask 10 ![.empty, node420, node427, node243]

private def node429 : MidTree 4 := .split 1 11 node405 node428

private def node430 : MidTree 4 := .split 2 11 node0 node429

private def node431 : MidTree 4 := .midState node9

private def node432 : MidTree 4 := .askAt 1 9 ![.empty, .empty, node431, node86]

private def node433 : MidTree 4 := .split 0 9 node432 node8

private def node434 : MidTree 4 := .split 3 5 node364 node433

private def node435 : MidTree 4 := .split 2 17 node0 node434

private def node436 : MidTree 4 := .split 1 11 node8 node378

private def node437 : MidTree 4 := .split 2 13 node0 node436

private def node438 : MidTree 4 := .split 3 10 node437 node4

private def node439 : MidTree 4 := .endState node438

private def node440 : MidTree 4 := .ask 8 ![node439, node394, node6, node7]

private def node441 : MidTree 4 := .split 0 13 node435 node440

private def node442 : MidTree 4 := .split 3 10 node441 node4

private def node443 : MidTree 4 := .split 2 11 node5 node442

private def node444 : MidTree 4 := .endState node443

private def node445 : MidTree 4 := .ask 6 ![node80, node444, node6, node7]

private def node446 : MidTree 4 := .split 0 10 node430 node445

private def node447 : MidTree 4 := .split 2 5 node104 node110

private def node448 : MidTree 4 := .ask 7 ![node128, .empty, .empty, node1]

private def node449 : MidTree 4 := .split 2 5 node448 node129

private def node450 : MidTree 4 := .split 3 17 node447 node449

private def node451 : MidTree 4 := .split 0 7 node450 node4

private def node452 : MidTree 4 := .endState node451

private def node453 : MidTree 4 := .split 2 9 node452 node119

private def node454 : MidTree 4 := .split 3 11 node1 node453

private def node455 : MidTree 4 := .split 1 6 node120 node123

private def node456 : MidTree 4 := .split 0 1 node455 node4

private def node457 : MidTree 4 := .split 3 14 node0 node456

private def node458 : MidTree 4 := .split 1 8 node457 node110

private def node459 : MidTree 4 := .split 0 3 node458 node4

private def node460 : MidTree 4 := .split 0 1 node143 node4

private def node461 : MidTree 4 := .split 1 6 node120 node133

private def node462 : MidTree 4 := .split 0 1 node461 node4

private def node463 : MidTree 4 := .split 3 20 node460 node462

private def node464 : MidTree 4 := .split 1 8 node463 node129

private def node465 : MidTree 4 := .split 0 3 node464 node4

private def node466 : MidTree 4 := .split 3 17 node459 node465

private def node467 : MidTree 4 := .split 1 11 node466 node110

private def node468 : MidTree 4 := .split 0 7 node467 node4

private def node469 : MidTree 4 := .split 3 11 node0 node468

private def node470 : MidTree 4 := .endState node469

private def node471 : MidTree 4 := .askAt 1 3 ![node32, node454, node470, node1]

private def node472 : MidTree 4 := .split 2 9 node471 node114

private def node473 : MidTree 4 := .split 0 8 node472 node4

private def node474 : MidTree 4 := .split 3 11 node0 node473

private def node475 : MidTree 4 := .endState node474

private def node476 : MidTree 4 := .ask 5 ![node32, node475, node192, node1]

private def node477 : MidTree 4 := .split 2 11 node476 node429

private def node478 : MidTree 4 := .split 0 10 node477 node4

private def node479 : MidTree 4 := .split 3 11 node446 node478

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 11)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node479.checkMoves 11 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 11 none (equalGuardCells 11) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 9*b ≤ 4*d) (high : 2*d ≤ 5*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(5*b-2*d)/2,d-(9/4)*b] : Fin 2 → ℝ) r / (4/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<11) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node479 11 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2,cost3] <;> linarith

end AnchoredUpper

end Patrolling
