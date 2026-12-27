import Bound.AnchoredMetric
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric15

private def cap : CenteredBox 4 := ![(1,29),(0,29),(1,30),(0,30)]

def pos (i : Fin 1) (j : Fin 16) : ℕ :=
  (#[#[0,3,6,9,12,15,18,21,24,27,30,33,36,39,42,45]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[6,12,12,15]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30,30,30],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30,30,30],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30,30,30,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,8,8,10]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30,30,30,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,4,4,5]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27],
    #[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 31) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30],
    #[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,30,30,30,30]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost2]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 15 → ℕ := ![![lo0,lo1,lo2]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 15 → ℕ := ![![hi0,hi1,hi2]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![2/3]

private def node0 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .endState node1

private def node3 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node4 : MidTree 4 := .split 3 15 node3 node1

private def node5 : MidTree 4 := .endState node4

private def node6 : MidTree 4 := .endState node0

private def node7 : MidTree 4 := .ask 10 ![.empty, node5, .empty, node6]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .ask 4 ![.empty, node2, node8, .empty]

private def node10 : MidTree 4 := .endState node9

private def node11 : MidTree 4 := .ask 10 ![.empty, node2, .empty, node6]

private def node12 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, node6]

private def node13 : MidTree 4 := .ask 4 ![.empty, node2, .empty, .empty]

private def node14 : MidTree 4 := .split 3 19 node0 node13

private def node15 : MidTree 4 := .split 1 4 node14 node14

private def node16 : MidTree 4 := .split 3 23 node15 node13

private def node17 : MidTree 4 := .split 1 9 node16 node1

private def node18 : MidTree 4 := .split 3 15 node3 node17

private def node19 : MidTree 4 := .endState node18

private def node20 : MidTree 4 := .split 2 21 node0 node13

private def node21 : MidTree 4 := .split 1 9 node20 node1

private def node22 : MidTree 4 := .split 2 14 node0 node21

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 10 ![.empty, .empty, node19, node23]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .midState node0

private def node27 : MidTree 4 := .split 3 15 node26 node2

private def node28 : MidTree 4 := .ask 4 ![.empty, node27, .empty, node26]

private def node29 : MidTree 4 := .endState node28

private def node30 : MidTree 4 := .endState node3

private def node31 : MidTree 4 := .ask 8 ![node25, .empty, node29, node30]

private def node32 : MidTree 4 := .split 0 16 node12 node31

private def node33 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node34 : MidTree 4 := .split 3 19 node0 node33

private def node35 : MidTree 4 := .split 0 14 node14 node34

private def node36 : MidTree 4 := .split 0 14 node14 node14

private def node37 : MidTree 4 := .split 1 2 node35 node36

private def node38 : MidTree 4 := .split 3 21 node37 node13

private def node39 : MidTree 4 := .split 1 2 node34 node14

private def node40 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node41 : MidTree 4 := .split 3 21 node39 node40

private def node42 : MidTree 4 := .split 0 16 node38 node41

private def node43 : MidTree 4 := .split 1 7 node36 node1

private def node44 : MidTree 4 := .split 3 21 node43 node13

private def node45 : MidTree 4 := .split 1 7 node14 node1

private def node46 : MidTree 4 := .split 3 21 node45 node13

private def node47 : MidTree 4 := .split 0 16 node44 node46

private def node48 : MidTree 4 := .split 1 4 node42 node47

private def node49 : MidTree 4 := .split 3 24 node48 node13

private def node50 : MidTree 4 := .split 1 9 node49 node1

private def node51 : MidTree 4 := .split 3 17 node3 node50

private def node52 : MidTree 4 := .endState node51

private def node53 : MidTree 4 := .ask 10 ![.empty, .empty, node52, node23]

private def node54 : MidTree 4 := .endState node53

private def node55 : MidTree 4 := .split 3 11 node26 node2

private def node56 : MidTree 4 := .split 2 16 node30 node55

private def node57 : MidTree 4 := .split 2 16 node6 node55

private def node58 : MidTree 4 := .split 0 17 node56 node57

private def node59 : MidTree 4 := .split 3 17 node58 node2

private def node60 : MidTree 4 := .ask 4 ![.empty, node59, .empty, node26]

private def node61 : MidTree 4 := .endState node60

private def node62 : MidTree 4 := .ask 8 ![node54, .empty, node61, node30]

private def node63 : MidTree 4 := .split 0 16 node12 node62

private def node64 : MidTree 4 := .split 3 23 node32 node63

private def node65 : MidTree 4 := .ask 8 ![node25, .empty, node29, node6]

private def node66 : MidTree 4 := .split 0 18 node64 node65

private def node67 : MidTree 4 := .split 3 20 node0 node13

private def node68 : MidTree 4 := .split 1 11 node67 node1

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .split 1 11 node20 node1

private def node71 : MidTree 4 := .split 2 14 node0 node70

private def node72 : MidTree 4 := .endState node71

private def node73 : MidTree 4 := .ask 10 ![.empty, node2, node69, node72]

private def node74 : MidTree 4 := .split 3 20 node0 node73

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 8 ![node75, .empty, node29, node30]

private def node77 : MidTree 4 := .split 0 16 node12 node76

private def node78 : MidTree 4 := .split 1 1 node14 node14

private def node79 : MidTree 4 := .split 1 1 node34 node14

private def node80 : MidTree 4 := .split 0 14 node78 node79

private def node81 : MidTree 4 := .split 3 21 node80 node13

private def node82 : MidTree 4 := .split 3 21 node79 node40

private def node83 : MidTree 4 := .split 0 16 node81 node82

private def node84 : MidTree 4 := .split 1 5 node14 node14

private def node85 : MidTree 4 := .split 0 14 node84 node84

private def node86 : MidTree 4 := .split 3 21 node85 node13

private def node87 : MidTree 4 := .split 3 21 node84 node13

private def node88 : MidTree 4 := .split 0 16 node86 node87

private def node89 : MidTree 4 := .split 1 3 node83 node88

private def node90 : MidTree 4 := .split 3 24 node89 node13

private def node91 : MidTree 4 := .split 1 7 node90 node1

private def node92 : MidTree 4 := .split 3 17 node3 node91

private def node93 : MidTree 4 := .endState node92

private def node94 : MidTree 4 := .split 1 7 node20 node1

private def node95 : MidTree 4 := .split 2 14 node0 node94

private def node96 : MidTree 4 := .endState node95

private def node97 : MidTree 4 := .ask 10 ![.empty, .empty, node93, node96]

private def node98 : MidTree 4 := .split 1 7 node97 node1

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 8 ![node99, .empty, node61, node30]

private def node101 : MidTree 4 := .split 0 16 node12 node100

private def node102 : MidTree 4 := .split 3 23 node77 node101

private def node103 : MidTree 4 := .ask 8 ![node75, .empty, node29, node6]

private def node104 : MidTree 4 := .split 0 18 node102 node103

private def node105 : MidTree 4 := .split 1 3 node66 node104

private def node106 : MidTree 4 := .split 1 1 node67 node67

private def node107 : MidTree 4 := .split 3 20 node0 node33

private def node108 : MidTree 4 := .split 1 1 node107 node107

private def node109 : MidTree 4 := .split 0 14 node106 node108

private def node110 : MidTree 4 := .split 0 14 node67 node67

private def node111 : MidTree 4 := .split 1 2 node109 node110

private def node112 : MidTree 4 := .split 3 21 node111 node13

private def node113 : MidTree 4 := .split 0 18 node108 node108

private def node114 : MidTree 4 := .split 0 18 node67 node67

private def node115 : MidTree 4 := .split 1 2 node113 node114

private def node116 : MidTree 4 := .split 3 21 node115 node40

private def node117 : MidTree 4 := .split 0 16 node112 node116

private def node118 : MidTree 4 := .split 1 6 node67 node67

private def node119 : MidTree 4 := .split 0 14 node118 node118

private def node120 : MidTree 4 := .split 1 7 node119 node1

private def node121 : MidTree 4 := .split 3 21 node120 node13

private def node122 : MidTree 4 := .split 0 18 node118 node118

private def node123 : MidTree 4 := .split 1 7 node122 node1

private def node124 : MidTree 4 := .split 3 21 node123 node13

private def node125 : MidTree 4 := .split 0 16 node121 node124

private def node126 : MidTree 4 := .split 1 4 node117 node125

private def node127 : MidTree 4 := .split 3 24 node126 node13

private def node128 : MidTree 4 := .split 1 9 node127 node1

private def node129 : MidTree 4 := .split 3 18 node3 node128

private def node130 : MidTree 4 := .endState node129

private def node131 : MidTree 4 := .ask 10 ![.empty, .empty, node130, node23]

private def node132 : MidTree 4 := .endState node131

private def node133 : MidTree 4 := .split 3 12 node26 node2

private def node134 : MidTree 4 := .split 2 16 node30 node133

private def node135 : MidTree 4 := .split 2 16 node6 node133

private def node136 : MidTree 4 := .split 0 17 node134 node135

private def node137 : MidTree 4 := .split 3 18 node136 node2

private def node138 : MidTree 4 := .ask 4 ![.empty, node137, .empty, node26]

private def node139 : MidTree 4 := .endState node138

private def node140 : MidTree 4 := .ask 8 ![node132, .empty, node139, .empty]

private def node141 : MidTree 4 := .split 0 16 node12 node140

private def node142 : MidTree 4 := .endState node14

private def node143 : MidTree 4 := .ask 10 ![.empty, .empty, node142, node23]

private def node144 : MidTree 4 := .endState node143

private def node145 : MidTree 4 := .split 3 14 node26 node2

private def node146 : MidTree 4 := .split 2 16 node6 node145

private def node147 : MidTree 4 := .split 0 17 node146 node146

private def node148 : MidTree 4 := .split 3 19 node147 node2

private def node149 : MidTree 4 := .ask 4 ![.empty, node148, .empty, .empty]

private def node150 : MidTree 4 := .endState node149

private def node151 : MidTree 4 := .ask 8 ![node144, .empty, node150, .empty]

private def node152 : MidTree 4 := .split 0 16 node12 node151

private def node153 : MidTree 4 := .split 3 28 node141 node152

private def node154 : MidTree 4 := .split 0 20 node134 node135

private def node155 : MidTree 4 := .split 3 18 node154 node2

private def node156 : MidTree 4 := .ask 4 ![.empty, node155, .empty, node26]

private def node157 : MidTree 4 := .endState node156

private def node158 : MidTree 4 := .ask 8 ![node132, .empty, node157, .empty]

private def node159 : MidTree 4 := .split 0 18 node153 node158

private def node160 : MidTree 4 := .split 1 1 node107 node67

private def node161 : MidTree 4 := .split 0 14 node106 node160

private def node162 : MidTree 4 := .split 3 21 node161 node13

private def node163 : MidTree 4 := .split 0 18 node107 node107

private def node164 : MidTree 4 := .split 1 1 node163 node114

private def node165 : MidTree 4 := .split 3 21 node164 node40

private def node166 : MidTree 4 := .split 0 16 node162 node165

private def node167 : MidTree 4 := .split 1 5 node67 node67

private def node168 : MidTree 4 := .split 0 14 node167 node167

private def node169 : MidTree 4 := .split 3 21 node168 node13

private def node170 : MidTree 4 := .split 1 5 node114 node114

private def node171 : MidTree 4 := .split 3 21 node170 node13

private def node172 : MidTree 4 := .split 0 16 node169 node171

private def node173 : MidTree 4 := .split 1 3 node166 node172

private def node174 : MidTree 4 := .split 3 24 node173 node13

private def node175 : MidTree 4 := .split 1 7 node174 node1

private def node176 : MidTree 4 := .split 3 18 node3 node175

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .ask 10 ![.empty, .empty, node177, node96]

private def node179 : MidTree 4 := .split 1 7 node178 node1

private def node180 : MidTree 4 := .endState node179

private def node181 : MidTree 4 := .ask 8 ![node180, .empty, node139, .empty]

private def node182 : MidTree 4 := .split 0 16 node12 node181

private def node183 : MidTree 4 := .midState node1

private def node184 : MidTree 4 := .split 3 19 node0 node1

private def node185 : MidTree 4 := .split 1 11 node14 node184

private def node186 : MidTree 4 := .endState node185

private def node187 : MidTree 4 := .ask 10 ![.empty, node183, node186, node72]

private def node188 : MidTree 4 := .endState node187

private def node189 : MidTree 4 := .ask 8 ![node188, .empty, node150, .empty]

private def node190 : MidTree 4 := .split 0 16 node12 node189

private def node191 : MidTree 4 := .split 3 28 node182 node190

private def node192 : MidTree 4 := .ask 8 ![node180, .empty, node157, .empty]

private def node193 : MidTree 4 := .split 0 18 node191 node192

private def node194 : MidTree 4 := .split 1 3 node159 node193

private def node195 : MidTree 4 := .split 3 25 node105 node194

private def node196 : MidTree 4 := .ask 8 ![.empty, .empty, node29, node6]

private def node197 : MidTree 4 := .split 0 21 node195 node196

private def node198 : MidTree 4 := .split 1 7 node197 node1

private def node199 : MidTree 4 := .split 0 14 node11 node198

private def node200 : MidTree 4 := .split 1 14 node199 node1

private def node201 : MidTree 4 := .endState node200

private def node202 : MidTree 4 := .ask 6 ![node10, node2, node201, .empty]

private def node203 : MidTree 4 := .endState node202

private def node204 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, node203]

private def node205 : MidTree 4 := .endState node204

private def node206 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node207 : MidTree 4 := .split 3 16 node206 node1

private def node208 : MidTree 4 := .ask 10 ![.empty, .empty, node6, .empty]

private def node209 : MidTree 4 := .split 3 9 node208 node1

private def node210 : MidTree 4 := .split 2 23 node209 node209

private def node211 : MidTree 4 := .split 3 16 node210 node1

private def node212 : MidTree 4 := .split 2 15 node207 node211

private def node213 : MidTree 4 := .endState node212

private def node214 : MidTree 4 := .ask 11 ![.empty, .empty, node6, .empty]

private def node215 : MidTree 4 := .split 3 10 node208 node1

private def node216 : MidTree 4 := .split 3 10 node214 node1

private def node217 : MidTree 4 := .split 0 14 node215 node216

private def node218 : MidTree 4 := .split 2 26 node217 node217

private def node219 : MidTree 4 := .split 3 6 node214 node218

private def node220 : MidTree 4 := .split 2 21 node0 node219

private def node221 : MidTree 4 := .split 3 13 node220 node1

private def node222 : MidTree 4 := .endState node221

private def node223 : MidTree 4 := .split 1 11 node214 node1

private def node224 : MidTree 4 := .split 2 21 node0 node223

private def node225 : MidTree 4 := .split 1 17 node224 node1

private def node226 : MidTree 4 := .endState node225

private def node227 : MidTree 4 := .ask 5 ![.empty, node222, .empty, node226]

private def node228 : MidTree 4 := .split 2 19 node0 node227

private def node229 : MidTree 4 := .endState node228

private def node230 : MidTree 4 := .split 3 13 node6 node183

private def node231 : MidTree 4 := .ask 11 ![.empty, .empty, node230, node183]

private def node232 : MidTree 4 := .endState node231

private def node233 : MidTree 4 := .ask 7 ![node229, node232, node6, node2]

private def node234 : MidTree 4 := .split 3 10 node206 node1

private def node235 : MidTree 4 := .split 2 17 node234 node216

private def node236 : MidTree 4 := .endState node235

private def node237 : MidTree 4 := .split 1 17 node223 node1

private def node238 : MidTree 4 := .split 2 17 node0 node237

private def node239 : MidTree 4 := .endState node238

private def node240 : MidTree 4 := .ask 5 ![.empty, node236, node26, node239]

private def node241 : MidTree 4 := .endState node240

private def node242 : MidTree 4 := .split 3 16 node6 node183

private def node243 : MidTree 4 := .split 1 14 node242 node2

private def node244 : MidTree 4 := .split 0 13 node243 node243

private def node245 : MidTree 4 := .split 3 10 node6 node244

private def node246 : MidTree 4 := .ask 11 ![.empty, .empty, node245, .empty]

private def node247 : MidTree 4 := .endState node246

private def node248 : MidTree 4 := .ask 7 ![node241, node247, node6, .empty]

private def node249 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, node2]

private def node250 : MidTree 4 := .split 0 14 node248 node249

private def node251 : MidTree 4 := .ask 9 ![.empty, .empty, node30, .empty]

private def node252 : MidTree 4 := .split 2 24 node215 node215

private def node253 : MidTree 4 := .split 0 12 node252 node252

private def node254 : MidTree 4 := .split 3 8 node251 node253

private def node255 : MidTree 4 := .split 0 16 node215 node216

private def node256 : MidTree 4 := .split 2 24 node255 node255

private def node257 : MidTree 4 := .split 3 8 node214 node256

private def node258 : MidTree 4 := .split 0 14 node254 node257

private def node259 : MidTree 4 := .ask 9 ![.empty, .empty, .empty, .empty]

private def node260 : MidTree 4 := .ask 10 ![.empty, .empty, .empty, .empty]

private def node261 : MidTree 4 := .split 3 10 node260 node1

private def node262 : MidTree 4 := .split 2 28 node215 node261

private def node263 : MidTree 4 := .split 0 12 node262 node262

private def node264 : MidTree 4 := .split 3 8 node259 node263

private def node265 : MidTree 4 := .split 0 16 node261 node216

private def node266 : MidTree 4 := .split 2 28 node255 node265

private def node267 : MidTree 4 := .split 3 8 node214 node266

private def node268 : MidTree 4 := .split 0 14 node264 node267

private def node269 : MidTree 4 := .split 2 26 node258 node268

private def node270 : MidTree 4 := .split 3 5 node214 node269

private def node271 : MidTree 4 := .split 2 22 node0 node270

private def node272 : MidTree 4 := .split 3 11 node271 node1

private def node273 : MidTree 4 := .endState node272

private def node274 : MidTree 4 := .split 2 22 node0 node223

private def node275 : MidTree 4 := .split 1 17 node274 node1

private def node276 : MidTree 4 := .endState node275

private def node277 : MidTree 4 := .ask 5 ![.empty, node273, .empty, node276]

private def node278 : MidTree 4 := .split 2 21 node0 node277

private def node279 : MidTree 4 := .endState node278

private def node280 : MidTree 4 := .split 3 17 node6 node183

private def node281 : MidTree 4 := .split 1 14 node280 node2

private def node282 : MidTree 4 := .split 0 13 node281 node281

private def node283 : MidTree 4 := .split 3 11 node6 node282

private def node284 : MidTree 4 := .ask 11 ![.empty, .empty, node283, node183]

private def node285 : MidTree 4 := .endState node284

private def node286 : MidTree 4 := .ask 7 ![node279, node285, node6, .empty]

private def node287 : MidTree 4 := .split 0 14 node286 node249

private def node288 : MidTree 4 := .split 3 2 node250 node287

private def node289 : MidTree 4 := .split 0 16 node288 node249

private def node290 : MidTree 4 := .split 2 19 node3 node289

private def node291 : MidTree 4 := .split 2 22 node0 node219

private def node292 : MidTree 4 := .split 3 13 node291 node1

private def node293 : MidTree 4 := .endState node292

private def node294 : MidTree 4 := .ask 5 ![.empty, node293, .empty, node276]

private def node295 : MidTree 4 := .split 2 21 node0 node294

private def node296 : MidTree 4 := .endState node295

private def node297 : MidTree 4 := .ask 7 ![node296, node232, node6, node2]

private def node298 : MidTree 4 := .split 0 14 node297 node249

private def node299 : MidTree 4 := .split 0 16 node298 node249

private def node300 : MidTree 4 := .split 2 19 node3 node299

private def node301 : MidTree 4 := .split 3 4 node290 node300

private def node302 : MidTree 4 := .split 3 10 node3 node1

private def node303 : MidTree 4 := .split 2 19 node302 node216

private def node304 : MidTree 4 := .endState node303

private def node305 : MidTree 4 := .split 2 19 node3 node223

private def node306 : MidTree 4 := .split 1 17 node305 node1

private def node307 : MidTree 4 := .endState node306

private def node308 : MidTree 4 := .ask 5 ![.empty, node304, node26, node307]

private def node309 : MidTree 4 := .endState node308

private def node310 : MidTree 4 := .ask 7 ![node309, node247, .empty, .empty]

private def node311 : MidTree 4 := .split 0 14 node310 node249

private def node312 : MidTree 4 := .split 0 12 node209 node209

private def node313 : MidTree 4 := .split 2 22 node0 node312

private def node314 : MidTree 4 := .split 3 9 node214 node1

private def node315 : MidTree 4 := .split 2 22 node0 node314

private def node316 : MidTree 4 := .split 0 14 node313 node315

private def node317 : MidTree 4 := .split 3 11 node316 node1

private def node318 : MidTree 4 := .split 3 9 node260 node1

private def node319 : MidTree 4 := .split 0 12 node318 node318

private def node320 : MidTree 4 := .split 2 28 node312 node319

private def node321 : MidTree 4 := .split 2 28 node314 node314

private def node322 : MidTree 4 := .split 0 14 node320 node321

private def node323 : MidTree 4 := .split 3 11 node322 node1

private def node324 : MidTree 4 := .split 2 25 node317 node323

private def node325 : MidTree 4 := .split 3 7 node214 node324

private def node326 : MidTree 4 := .split 2 19 node3 node325

private def node327 : MidTree 4 := .endState node326

private def node328 : MidTree 4 := .split 1 10 node214 node1

private def node329 : MidTree 4 := .split 2 19 node3 node328

private def node330 : MidTree 4 := .split 1 16 node329 node1

private def node331 : MidTree 4 := .endState node330

private def node332 : MidTree 4 := .ask 5 ![.empty, node327, node6, node331]

private def node333 : MidTree 4 := .split 2 23 node215 node215

private def node334 : MidTree 4 := .split 0 12 node333 node333

private def node335 : MidTree 4 := .split 0 12 node215 node215

private def node336 : MidTree 4 := .split 2 24 node334 node335

private def node337 : MidTree 4 := .split 3 8 node251 node336

private def node338 : MidTree 4 := .split 2 23 node216 node216

private def node339 : MidTree 4 := .split 0 16 node333 node338

private def node340 : MidTree 4 := .split 2 24 node339 node255

private def node341 : MidTree 4 := .split 3 8 node214 node340

private def node342 : MidTree 4 := .split 0 14 node337 node341

private def node343 : MidTree 4 := .split 2 26 node342 node268

private def node344 : MidTree 4 := .split 3 5 node214 node343

private def node345 : MidTree 4 := .split 2 21 node0 node344

private def node346 : MidTree 4 := .split 3 11 node345 node1

private def node347 : MidTree 4 := .endState node346

private def node348 : MidTree 4 := .split 1 14 node214 node1

private def node349 : MidTree 4 := .endState node348

private def node350 : MidTree 4 := .ask 5 ![.empty, node347, .empty, node349]

private def node351 : MidTree 4 := .split 2 20 node3 node350

private def node352 : MidTree 4 := .split 2 22 node0 node254

private def node353 : MidTree 4 := .split 2 24 node216 node216

private def node354 : MidTree 4 := .split 0 16 node252 node353

private def node355 : MidTree 4 := .split 3 8 node214 node354

private def node356 : MidTree 4 := .split 2 22 node0 node355

private def node357 : MidTree 4 := .split 0 14 node352 node356

private def node358 : MidTree 4 := .split 2 27 node215 node261

private def node359 : MidTree 4 := .split 0 12 node358 node358

private def node360 : MidTree 4 := .split 0 12 node261 node261

private def node361 : MidTree 4 := .split 2 28 node359 node360

private def node362 : MidTree 4 := .split 3 8 node259 node361

private def node363 : MidTree 4 := .split 2 27 node216 node216

private def node364 : MidTree 4 := .split 0 16 node358 node363

private def node365 : MidTree 4 := .split 2 28 node364 node265

private def node366 : MidTree 4 := .split 3 8 node214 node365

private def node367 : MidTree 4 := .split 0 14 node362 node366

private def node368 : MidTree 4 := .split 2 25 node357 node367

private def node369 : MidTree 4 := .split 3 5 node214 node368

private def node370 : MidTree 4 := .split 2 19 node3 node369

private def node371 : MidTree 4 := .split 3 11 node370 node1

private def node372 : MidTree 4 := .endState node371

private def node373 : MidTree 4 := .split 3 11 node0 node1

private def node374 : MidTree 4 := .endState node373

private def node375 : MidTree 4 := .ask 5 ![.empty, node372, node374, node2]

private def node376 : MidTree 4 := .split 1 16 node351 node375

private def node377 : MidTree 4 := .split 3 6 node332 node376

private def node378 : MidTree 4 := .split 2 22 node0 node215

private def node379 : MidTree 4 := .split 0 12 node378 node378

private def node380 : MidTree 4 := .split 3 8 node251 node379

private def node381 : MidTree 4 := .split 2 20 node3 node380

private def node382 : MidTree 4 := .split 2 22 node0 node216

private def node383 : MidTree 4 := .split 0 16 node378 node382

private def node384 : MidTree 4 := .split 3 8 node214 node383

private def node385 : MidTree 4 := .split 2 20 node3 node384

private def node386 : MidTree 4 := .split 0 14 node381 node385

private def node387 : MidTree 4 := .split 3 5 node214 node386

private def node388 : MidTree 4 := .split 2 25 node215 node215

private def node389 : MidTree 4 := .split 0 12 node388 node388

private def node390 : MidTree 4 := .split 3 8 node251 node389

private def node391 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, .empty]

private def node392 : MidTree 4 := .split 2 29 node261 node391

private def node393 : MidTree 4 := .split 0 12 node392 node392

private def node394 : MidTree 4 := .split 3 8 node259 node393

private def node395 : MidTree 4 := .split 2 27 node390 node394

private def node396 : MidTree 4 := .split 2 25 node255 node255

private def node397 : MidTree 4 := .split 3 8 node214 node396

private def node398 : MidTree 4 := .split 2 29 node216 node391

private def node399 : MidTree 4 := .split 0 16 node392 node398

private def node400 : MidTree 4 := .split 3 8 node214 node399

private def node401 : MidTree 4 := .split 2 27 node397 node400

private def node402 : MidTree 4 := .split 0 14 node395 node401

private def node403 : MidTree 4 := .split 3 5 node214 node402

private def node404 : MidTree 4 := .split 2 23 node387 node403

private def node405 : MidTree 4 := .split 3 11 node404 node1

private def node406 : MidTree 4 := .endState node405

private def node407 : MidTree 4 := .split 2 23 node328 node328

private def node408 : MidTree 4 := .split 1 16 node407 node1

private def node409 : MidTree 4 := .endState node408

private def node410 : MidTree 4 := .ask 5 ![.empty, node406, .empty, node409]

private def node411 : MidTree 4 := .split 2 23 node377 node410

private def node412 : MidTree 4 := .ask 5 ![.empty, .empty, node374, node2]

private def node413 : MidTree 4 := .split 1 20 node411 node412

private def node414 : MidTree 4 := .endState node413

private def node415 : MidTree 4 := .ask 7 ![node414, node285, .empty, .empty]

private def node416 : MidTree 4 := .split 0 14 node415 node249

private def node417 : MidTree 4 := .split 3 2 node311 node416

private def node418 : MidTree 4 := .endState node216

private def node419 : MidTree 4 := .ask 5 ![.empty, node418, .empty, node226]

private def node420 : MidTree 4 := .endState node419

private def node421 : MidTree 4 := .ask 7 ![node420, node247, .empty, .empty]

private def node422 : MidTree 4 := .split 0 14 node421 node249

private def node423 : MidTree 4 := .ask 5 ![.empty, node347, .empty, node226]

private def node424 : MidTree 4 := .endState node423

private def node425 : MidTree 4 := .ask 7 ![node424, node285, .empty, .empty]

private def node426 : MidTree 4 := .split 0 14 node425 node249

private def node427 : MidTree 4 := .split 3 2 node422 node426

private def node428 : MidTree 4 := .split 2 27 node417 node427

private def node429 : MidTree 4 := .split 0 16 node428 node249

private def node430 : MidTree 4 := .split 3 11 node253 node1

private def node431 : MidTree 4 := .split 2 22 node0 node430

private def node432 : MidTree 4 := .split 3 11 node354 node1

private def node433 : MidTree 4 := .split 2 22 node0 node432

private def node434 : MidTree 4 := .split 0 14 node431 node433

private def node435 : MidTree 4 := .split 3 13 node434 node1

private def node436 : MidTree 4 := .split 3 11 node359 node1

private def node437 : MidTree 4 := .split 3 11 node360 node1

private def node438 : MidTree 4 := .split 2 28 node436 node437

private def node439 : MidTree 4 := .split 3 11 node364 node1

private def node440 : MidTree 4 := .split 3 11 node265 node1

private def node441 : MidTree 4 := .split 2 28 node439 node440

private def node442 : MidTree 4 := .split 0 14 node438 node441

private def node443 : MidTree 4 := .split 3 13 node442 node1

private def node444 : MidTree 4 := .split 2 25 node435 node443

private def node445 : MidTree 4 := .split 3 8 node214 node444

private def node446 : MidTree 4 := .split 2 19 node3 node445

private def node447 : MidTree 4 := .endState node446

private def node448 : MidTree 4 := .ask 5 ![.empty, node447, node6, node307]

private def node449 : MidTree 4 := .split 3 13 node376 node1

private def node450 : MidTree 4 := .split 2 20 node3 node215

private def node451 : MidTree 4 := .split 2 20 node3 node216

private def node452 : MidTree 4 := .split 0 14 node450 node451

private def node453 : MidTree 4 := .split 3 6 node214 node452

private def node454 : MidTree 4 := .split 0 14 node358 node363

private def node455 : MidTree 4 := .split 3 6 node214 node454

private def node456 : MidTree 4 := .split 2 23 node453 node455

private def node457 : MidTree 4 := .split 3 13 node456 node1

private def node458 : MidTree 4 := .endState node457

private def node459 : MidTree 4 := .ask 5 ![.empty, node458, .empty, node409]

private def node460 : MidTree 4 := .split 2 23 node449 node459

private def node461 : MidTree 4 := .split 3 13 node0 node1

private def node462 : MidTree 4 := .endState node461

private def node463 : MidTree 4 := .ask 5 ![.empty, .empty, node462, node2]

private def node464 : MidTree 4 := .split 1 20 node460 node463

private def node465 : MidTree 4 := .split 3 8 node448 node464

private def node466 : MidTree 4 := .endState node465

private def node467 : MidTree 4 := .ask 7 ![node466, node232, .empty, node2]

private def node468 : MidTree 4 := .split 0 14 node467 node249

private def node469 : MidTree 4 := .endState node227

private def node470 : MidTree 4 := .ask 7 ![node469, node232, .empty, node2]

private def node471 : MidTree 4 := .split 0 14 node470 node249

private def node472 : MidTree 4 := .split 2 27 node468 node471

private def node473 : MidTree 4 := .split 0 16 node472 node249

private def node474 : MidTree 4 := .split 3 4 node429 node473

private def node475 : MidTree 4 := .split 2 23 node301 node474

private def node476 : MidTree 4 := .split 0 12 node233 node475

private def node477 : MidTree 4 := .split 2 19 node0 node423

private def node478 : MidTree 4 := .split 3 13 node477 node1

private def node479 : MidTree 4 := .endState node478

private def node480 : MidTree 4 := .split 3 15 node6 node183

private def node481 : MidTree 4 := .ask 11 ![.empty, .empty, node480, node183]

private def node482 : MidTree 4 := .endState node481

private def node483 : MidTree 4 := .ask 7 ![node479, node482, node462, node2]

private def node484 : MidTree 4 := .split 2 17 node0 node314

private def node485 : MidTree 4 := .endState node484

private def node486 : MidTree 4 := .ask 5 ![.empty, node485, node6, node239]

private def node487 : MidTree 4 := .split 3 10 node486 node1

private def node488 : MidTree 4 := .endState node487

private def node489 : MidTree 4 := .split 3 10 node0 node1

private def node490 : MidTree 4 := .endState node489

private def node491 : MidTree 4 := .ask 7 ![node488, node482, node490, node2]

private def node492 : MidTree 4 := .split 0 14 node491 node249

private def node493 : MidTree 4 := .split 3 11 node492 node1

private def node494 : MidTree 4 := .split 0 16 node493 node249

private def node495 : MidTree 4 := .split 2 19 node3 node494

private def node496 : MidTree 4 := .split 3 13 node495 node1

private def node497 : MidTree 4 := .split 2 19 node0 node314

private def node498 : MidTree 4 := .endState node497

private def node499 : MidTree 4 := .ask 5 ![.empty, node498, node6, node307]

private def node500 : MidTree 4 := .split 3 10 node499 node1

private def node501 : MidTree 4 := .endState node500

private def node502 : MidTree 4 := .ask 7 ![node501, node482, .empty, node2]

private def node503 : MidTree 4 := .split 0 14 node502 node249

private def node504 : MidTree 4 := .split 3 11 node503 node1

private def node505 : MidTree 4 := .split 2 24 node312 node312

private def node506 : MidTree 4 := .split 2 24 node314 node314

private def node507 : MidTree 4 := .split 0 14 node505 node506

private def node508 : MidTree 4 := .split 3 11 node507 node1

private def node509 : MidTree 4 := .split 2 28 node209 node318

private def node510 : MidTree 4 := .split 0 12 node509 node509

private def node511 : MidTree 4 := .split 0 14 node510 node321

private def node512 : MidTree 4 := .split 3 11 node511 node1

private def node513 : MidTree 4 := .split 2 26 node508 node512

private def node514 : MidTree 4 := .split 3 7 node214 node513

private def node515 : MidTree 4 := .split 2 21 node0 node514

private def node516 : MidTree 4 := .split 3 15 node515 node1

private def node517 : MidTree 4 := .endState node516

private def node518 : MidTree 4 := .ask 5 ![.empty, node517, .empty, node226]

private def node519 : MidTree 4 := .endState node518

private def node520 : MidTree 4 := .ask 7 ![node519, node482, .empty, node2]

private def node521 : MidTree 4 := .split 0 14 node520 node249

private def node522 : MidTree 4 := .split 3 11 node521 node1

private def node523 : MidTree 4 := .split 2 27 node504 node522

private def node524 : MidTree 4 := .split 0 16 node523 node249

private def node525 : MidTree 4 := .split 3 13 node524 node1

private def node526 : MidTree 4 := .split 2 23 node496 node525

private def node527 : MidTree 4 := .split 0 12 node483 node526

private def node528 : MidTree 4 := .split 3 8 node476 node527

private def node529 : MidTree 4 := .split 2 15 node3 node528

private def node530 : MidTree 4 := .endState node529

private def node531 : MidTree 4 := .ask 10 ![.empty, node530, node6, .empty]

private def node532 : MidTree 4 := .endState node531

private def node533 : MidTree 4 := .ask 4 ![.empty, node213, node8, node532]

private def node534 : MidTree 4 := .endState node533

private def node535 : MidTree 4 := .split 3 16 node3 node1

private def node536 : MidTree 4 := .endState node535

private def node537 : MidTree 4 := .ask 10 ![.empty, node536, .empty, node6]

private def node538 : MidTree 4 := .split 0 15 node12 node31

private def node539 : MidTree 4 := .split 3 19 node0 node73

private def node540 : MidTree 4 := .endState node539

private def node541 : MidTree 4 := .ask 8 ![node540, .empty, node29, node30]

private def node542 : MidTree 4 := .split 0 15 node12 node541

private def node543 : MidTree 4 := .split 1 3 node538 node542

private def node544 : MidTree 4 := .split 3 17 node3 node543

private def node545 : MidTree 4 := .split 3 16 node3 node179

private def node546 : MidTree 4 := .endState node545

private def node547 : MidTree 4 := .ask 8 ![node546, .empty, node29, node6]

private def node548 : MidTree 4 := .split 0 18 node544 node547

private def node549 : MidTree 4 := .split 1 7 node548 node1

private def node550 : MidTree 4 := .split 0 16 node67 node67

private def node551 : MidTree 4 := .split 1 4 node550 node550

private def node552 : MidTree 4 := .split 3 23 node551 node13

private def node553 : MidTree 4 := .split 1 9 node552 node1

private def node554 : MidTree 4 := .split 3 16 node3 node553

private def node555 : MidTree 4 := .endState node554

private def node556 : MidTree 4 := .ask 10 ![.empty, .empty, node555, node23]

private def node557 : MidTree 4 := .endState node556

private def node558 : MidTree 4 := .split 3 16 node26 node2

private def node559 : MidTree 4 := .ask 4 ![.empty, node558, .empty, node26]

private def node560 : MidTree 4 := .endState node559

private def node561 : MidTree 4 := .ask 8 ![node557, .empty, node560, node30]

private def node562 : MidTree 4 := .split 0 15 node12 node561

private def node563 : MidTree 4 := .split 1 3 node550 node550

private def node564 : MidTree 4 := .split 3 23 node563 node13

private def node565 : MidTree 4 := .split 1 7 node564 node1

private def node566 : MidTree 4 := .split 3 16 node3 node565

private def node567 : MidTree 4 := .endState node566

private def node568 : MidTree 4 := .ask 10 ![.empty, .empty, node567, node96]

private def node569 : MidTree 4 := .split 1 7 node568 node1

private def node570 : MidTree 4 := .split 0 16 node37 node39

private def node571 : MidTree 4 := .split 3 17 node3 node570

private def node572 : MidTree 4 := .split 1 8 node36 node1

private def node573 : MidTree 4 := .split 1 8 node14 node1

private def node574 : MidTree 4 := .split 0 16 node572 node573

private def node575 : MidTree 4 := .split 3 17 node3 node574

private def node576 : MidTree 4 := .split 1 5 node571 node575

private def node577 : MidTree 4 := .split 3 21 node576 node13

private def node578 : MidTree 4 := .split 1 11 node577 node1

private def node579 : MidTree 4 := .endState node578

private def node580 : MidTree 4 := .ask 10 ![.empty, node2, node579, node72]

private def node581 : MidTree 4 := .split 3 21 node569 node580

private def node582 : MidTree 4 := .endState node581

private def node583 : MidTree 4 := .ask 8 ![node582, .empty, node560, node30]

private def node584 : MidTree 4 := .split 0 15 node12 node583

private def node585 : MidTree 4 := .split 1 3 node562 node584

private def node586 : MidTree 4 := .split 0 15 node12 node140

private def node587 : MidTree 4 := .split 0 15 node12 node181

private def node588 : MidTree 4 := .split 1 3 node586 node587

private def node589 : MidTree 4 := .split 3 26 node585 node588

private def node590 : MidTree 4 := .ask 8 ![node582, .empty, node560, node6]

private def node591 : MidTree 4 := .split 0 18 node589 node590

private def node592 : MidTree 4 := .split 1 7 node591 node1

private def node593 : MidTree 4 := .split 3 21 node549 node592

private def node594 : MidTree 4 := .split 0 12 node537 node593

private def node595 : MidTree 4 := .split 1 14 node594 node1

private def node596 : MidTree 4 := .endState node595

private def node597 : MidTree 4 := .ask 6 ![node534, node2, node596, .empty]

private def node598 : MidTree 4 := .endState node597

private def node599 : MidTree 4 := .ask 11 ![.empty, .empty, node205, node598]

private def node600 : MidTree 4 := .split 3 14 node0 node1

private def node601 : MidTree 4 := .endState node600

private def node602 : MidTree 4 := .ask 5 ![.empty, .empty, node601, node2]

private def node603 : MidTree 4 := .endState node602

private def node604 : MidTree 4 := .ask 11 ![.empty, node603, node6, .empty]

private def node605 : MidTree 4 := .endState node604

private def node606 : MidTree 4 := .split 3 11 node505 node1

private def node607 : MidTree 4 := .split 3 11 node506 node1

private def node608 : MidTree 4 := .split 0 14 node606 node607

private def node609 : MidTree 4 := .split 3 11 node510 node1

private def node610 : MidTree 4 := .split 3 11 node321 node1

private def node611 : MidTree 4 := .split 0 14 node609 node610

private def node612 : MidTree 4 := .split 2 26 node608 node611

private def node613 : MidTree 4 := .split 3 7 node214 node612

private def node614 : MidTree 4 := .split 2 21 node0 node613

private def node615 : MidTree 4 := .split 3 14 node614 node1

private def node616 : MidTree 4 := .endState node615

private def node617 : MidTree 4 := .split 1 9 node214 node1

private def node618 : MidTree 4 := .split 2 21 node0 node617

private def node619 : MidTree 4 := .split 1 16 node618 node1

private def node620 : MidTree 4 := .endState node619

private def node621 : MidTree 4 := .ask 5 ![.empty, node616, .empty, node620]

private def node622 : MidTree 4 := .split 2 19 node0 node621

private def node623 : MidTree 4 := .endState node622

private def node624 : MidTree 4 := .split 3 14 node6 node183

private def node625 : MidTree 4 := .ask 11 ![.empty, .empty, node624, node183]

private def node626 : MidTree 4 := .endState node625

private def node627 : MidTree 4 := .ask 7 ![node623, node626, node6, node2]

private def node628 : MidTree 4 := .split 2 22 node0 node617

private def node629 : MidTree 4 := .split 1 16 node628 node1

private def node630 : MidTree 4 := .endState node629

private def node631 : MidTree 4 := .ask 5 ![.empty, node273, .empty, node630]

private def node632 : MidTree 4 := .split 2 21 node0 node631

private def node633 : MidTree 4 := .endState node632

private def node634 : MidTree 4 := .ask 7 ![node633, node285, node6, .empty]

private def node635 : MidTree 4 := .split 0 14 node634 node249

private def node636 : MidTree 4 := .split 2 19 node3 node635

private def node637 : MidTree 4 := .split 2 17 node206 node617

private def node638 : MidTree 4 := .split 1 16 node637 node1

private def node639 : MidTree 4 := .endState node638

private def node640 : MidTree 4 := .ask 5 ![.empty, node485, node6, node639]

private def node641 : MidTree 4 := .split 3 9 node640 node1

private def node642 : MidTree 4 := .endState node641

private def node643 : MidTree 4 := .ask 7 ![node642, node626, node6, node2]

private def node644 : MidTree 4 := .split 0 14 node643 node249

private def node645 : MidTree 4 := .split 2 19 node3 node644

private def node646 : MidTree 4 := .split 3 4 node636 node645

private def node647 : MidTree 4 := .split 0 11 node627 node646

private def node648 : MidTree 4 := .split 2 19 node3 node617

private def node649 : MidTree 4 := .split 1 16 node648 node1

private def node650 : MidTree 4 := .endState node649

private def node651 : MidTree 4 := .ask 5 ![.empty, node498, node6, node650]

private def node652 : MidTree 4 := .split 3 9 node651 node1

private def node653 : MidTree 4 := .endState node652

private def node654 : MidTree 4 := .ask 7 ![node653, node626, .empty, node2]

private def node655 : MidTree 4 := .ask 5 ![.empty, node327, node6, node349]

private def node656 : MidTree 4 := .midState node489

private def node657 : MidTree 4 := .split 2 25 node223 node223

private def node658 : MidTree 4 := .split 1 16 node657 node1

private def node659 : MidTree 4 := .split 2 19 node0 node658

private def node660 : MidTree 4 := .endState node659

private def node661 : MidTree 4 := .ask 5 ![.empty, node372, node656, node660]

private def node662 : MidTree 4 := .split 1 14 node451 node661

private def node663 : MidTree 4 := .split 3 6 node655 node662

private def node664 : MidTree 4 := .ask 5 ![.empty, node406, .empty, node349]

private def node665 : MidTree 4 := .split 2 23 node663 node664

private def node666 : MidTree 4 := .split 1 18 node665 node412

private def node667 : MidTree 4 := .endState node666

private def node668 : MidTree 4 := .ask 7 ![node667, node285, .empty, .empty]

private def node669 : MidTree 4 := .split 0 14 node668 node249

private def node670 : MidTree 4 := .ask 5 ![.empty, node347, .empty, node620]

private def node671 : MidTree 4 := .endState node670

private def node672 : MidTree 4 := .ask 7 ![node671, node285, .empty, .empty]

private def node673 : MidTree 4 := .split 0 14 node672 node249

private def node674 : MidTree 4 := .split 2 27 node669 node673

private def node675 : MidTree 4 := .split 0 14 node654 node249

private def node676 : MidTree 4 := .endState node621

private def node677 : MidTree 4 := .ask 7 ![node676, node626, .empty, node2]

private def node678 : MidTree 4 := .split 0 14 node677 node249

private def node679 : MidTree 4 := .split 2 27 node675 node678

private def node680 : MidTree 4 := .split 3 4 node674 node679

private def node681 : MidTree 4 := .split 0 11 node654 node680

private def node682 : MidTree 4 := .split 2 23 node647 node681

private def node683 : MidTree 4 := .ask 5 ![.empty, .empty, node6, node2]

private def node684 : MidTree 4 := .split 0 17 node682 node683

private def node685 : MidTree 4 := .split 2 15 node0 node684

private def node686 : MidTree 4 := .endState node685

private def node687 : MidTree 4 := .ask 9 ![node605, node686, node6, .empty]

private def node688 : MidTree 4 := .endState node687

private def node689 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node688]

private def node690 : MidTree 4 := .endState node689

private def node691 : MidTree 4 := .split 3 15 node0 node1

private def node692 : MidTree 4 := .endState node691

private def node693 : MidTree 4 := .ask 5 ![.empty, .empty, node692, node2]

private def node694 : MidTree 4 := .endState node693

private def node695 : MidTree 4 := .split 1 7 node67 node1

private def node696 : MidTree 4 := .split 3 13 node0 node695

private def node697 : MidTree 4 := .split 1 14 node696 node461

private def node698 : MidTree 4 := .endState node697

private def node699 : MidTree 4 := .midState node691

private def node700 : MidTree 4 := .split 1 3 node14 node14

private def node701 : MidTree 4 := .split 3 23 node700 node13

private def node702 : MidTree 4 := .split 1 7 node701 node1

private def node703 : MidTree 4 := .split 1 14 node702 node1

private def node704 : MidTree 4 := .split 3 15 node0 node703

private def node705 : MidTree 4 := .endState node704

private def node706 : MidTree 4 := .split 2 18 node0 node13

private def node707 : MidTree 4 := .split 1 7 node706 node1

private def node708 : MidTree 4 := .split 2 12 node0 node707

private def node709 : MidTree 4 := .split 1 14 node708 node1

private def node710 : MidTree 4 := .endState node709

private def node711 : MidTree 4 := .ask 10 ![.empty, node699, node705, node710]

private def node712 : MidTree 4 := .endState node711

private def node713 : MidTree 4 := .split 3 16 node0 node1

private def node714 : MidTree 4 := .endState node713

private def node715 : MidTree 4 := .ask 8 ![node712, node714, .empty, node6]

private def node716 : MidTree 4 := .endState node715

private def node717 : MidTree 4 := .ask 4 ![.empty, node2, node716, .empty]

private def node718 : MidTree 4 := .endState node717

private def node719 : MidTree 4 := .ask 11 ![.empty, node694, node698, node718]

private def node720 : MidTree 4 := .endState node719

private def node721 : MidTree 4 := .ask 5 ![.empty, node222, .empty, node620]

private def node722 : MidTree 4 := .split 2 19 node0 node721

private def node723 : MidTree 4 := .endState node722

private def node724 : MidTree 4 := .ask 7 ![node723, node232, node6, node2]

private def node725 : MidTree 4 := .split 0 14 node724 node683

private def node726 : MidTree 4 := .ask 5 ![.empty, node447, node6, node650]

private def node727 : MidTree 4 := .split 1 12 node378 node382

private def node728 : MidTree 4 := .split 3 11 node727 node1

private def node729 : MidTree 4 := .split 2 20 node3 node728

private def node730 : MidTree 4 := .midState node373

private def node731 : MidTree 4 := .ask 5 ![.empty, node372, node730, node660]

private def node732 : MidTree 4 := .split 1 14 node729 node731

private def node733 : MidTree 4 := .split 3 13 node732 node1

private def node734 : MidTree 4 := .ask 5 ![.empty, node458, .empty, node349]

private def node735 : MidTree 4 := .split 2 23 node733 node734

private def node736 : MidTree 4 := .split 1 18 node735 node463

private def node737 : MidTree 4 := .split 3 8 node726 node736

private def node738 : MidTree 4 := .endState node737

private def node739 : MidTree 4 := .ask 7 ![node738, node232, .empty, node2]

private def node740 : MidTree 4 := .split 0 14 node739 node249

private def node741 : MidTree 4 := .split 2 23 node725 node740

private def node742 : MidTree 4 := .split 2 19 node0 node670

private def node743 : MidTree 4 := .split 3 13 node742 node1

private def node744 : MidTree 4 := .endState node743

private def node745 : MidTree 4 := .ask 7 ![node744, node482, node462, node2]

private def node746 : MidTree 4 := .split 0 14 node745 node463

private def node747 : MidTree 4 := .split 3 13 node666 node1

private def node748 : MidTree 4 := .endState node747

private def node749 : MidTree 4 := .ask 7 ![node748, node482, .empty, node2]

private def node750 : MidTree 4 := .split 0 14 node749 node249

private def node751 : MidTree 4 := .split 2 23 node746 node750

private def node752 : MidTree 4 := .split 3 8 node741 node751

private def node753 : MidTree 4 := .split 0 19 node752 node463

private def node754 : MidTree 4 := .split 2 15 node0 node753

private def node755 : MidTree 4 := .endState node754

private def node756 : MidTree 4 := .ask 9 ![node720, node755, node6, .empty]

private def node757 : MidTree 4 := .endState node756

private def node758 : MidTree 4 := .ask 4 ![.empty, node690, .empty, node757]

private def node759 : MidTree 4 := .split 0 15 node599 node758

private def node760 : MidTree 4 := .split 2 15 node0 node759

private def node761 : MidTree 4 := .split 2 19 node0 node209

private def node762 : MidTree 4 := .endState node761

private def node763 : MidTree 4 := .ask 6 ![.empty, node762, node6, node2]

private def node764 : MidTree 4 := .split 0 10 node281 node281

private def node765 : MidTree 4 := .split 3 11 node6 node764

private def node766 : MidTree 4 := .ask 11 ![.empty, .empty, node765, node183]

private def node767 : MidTree 4 := .endState node766

private def node768 : MidTree 4 := .ask 7 ![node633, node767, node6, .empty]

private def node769 : MidTree 4 := .split 2 18 node234 node216

private def node770 : MidTree 4 := .endState node769

private def node771 : MidTree 4 := .split 2 18 node206 node617

private def node772 : MidTree 4 := .split 1 16 node771 node1

private def node773 : MidTree 4 := .endState node772

private def node774 : MidTree 4 := .ask 5 ![.empty, node770, node26, node773]

private def node775 : MidTree 4 := .endState node774

private def node776 : MidTree 4 := .ask 7 ![node775, node247, .empty, .empty]

private def node777 : MidTree 4 := .split 0 14 node776 node249

private def node778 : MidTree 4 := .split 2 21 node0 node777

private def node779 : MidTree 4 := .split 2 22 node0 node631

private def node780 : MidTree 4 := .endState node779

private def node781 : MidTree 4 := .ask 7 ![node780, node285, .empty, .empty]

private def node782 : MidTree 4 := .split 0 14 node781 node249

private def node783 : MidTree 4 := .split 2 21 node0 node782

private def node784 : MidTree 4 := .split 3 2 node778 node783

private def node785 : MidTree 4 := .split 0 12 node768 node784

private def node786 : MidTree 4 := .split 2 19 node3 node785

private def node787 : MidTree 4 := .split 3 11 node334 node1

private def node788 : MidTree 4 := .split 2 21 node0 node787

private def node789 : MidTree 4 := .split 3 11 node339 node1

private def node790 : MidTree 4 := .split 2 21 node0 node789

private def node791 : MidTree 4 := .split 0 14 node788 node790

private def node792 : MidTree 4 := .split 3 13 node791 node1

private def node793 : MidTree 4 := .split 2 26 node215 node215

private def node794 : MidTree 4 := .split 0 12 node793 node793

private def node795 : MidTree 4 := .split 3 11 node794 node1

private def node796 : MidTree 4 := .split 3 11 node393 node1

private def node797 : MidTree 4 := .split 2 27 node795 node796

private def node798 : MidTree 4 := .split 2 26 node216 node216

private def node799 : MidTree 4 := .split 0 16 node793 node798

private def node800 : MidTree 4 := .split 3 11 node799 node1

private def node801 : MidTree 4 := .split 3 11 node399 node1

private def node802 : MidTree 4 := .split 2 27 node800 node801

private def node803 : MidTree 4 := .split 0 14 node797 node802

private def node804 : MidTree 4 := .split 3 13 node803 node1

private def node805 : MidTree 4 := .split 2 24 node792 node804

private def node806 : MidTree 4 := .split 3 8 node214 node805

private def node807 : MidTree 4 := .split 2 18 node3 node806

private def node808 : MidTree 4 := .endState node807

private def node809 : MidTree 4 := .ask 5 ![.empty, node808, node6, node773]

private def node810 : MidTree 4 := .ask 5 ![.empty, node293, .empty, node630]

private def node811 : MidTree 4 := .split 2 22 node0 node810

private def node812 : MidTree 4 := .split 3 8 node809 node811

private def node813 : MidTree 4 := .endState node812

private def node814 : MidTree 4 := .ask 7 ![node813, node232, .empty, node2]

private def node815 : MidTree 4 := .split 0 14 node814 node249

private def node816 : MidTree 4 := .split 2 21 node0 node815

private def node817 : MidTree 4 := .split 2 18 node0 node314

private def node818 : MidTree 4 := .endState node817

private def node819 : MidTree 4 := .ask 5 ![.empty, node818, node6, node773]

private def node820 : MidTree 4 := .split 3 9 node819 node1

private def node821 : MidTree 4 := .endState node820

private def node822 : MidTree 4 := .ask 7 ![node821, node626, .empty, node2]

private def node823 : MidTree 4 := .split 0 14 node822 node249

private def node824 : MidTree 4 := .split 2 21 node0 node823

private def node825 : MidTree 4 := .split 3 7 node816 node824

private def node826 : MidTree 4 := .split 0 12 node643 node825

private def node827 : MidTree 4 := .split 2 19 node3 node826

private def node828 : MidTree 4 := .split 3 4 node786 node827

private def node829 : MidTree 4 := .ask 7 ![node667, node767, .empty, .empty]

private def node830 : MidTree 4 := .ask 5 ![.empty, node304, node26, node650]

private def node831 : MidTree 4 := .endState node830

private def node832 : MidTree 4 := .ask 7 ![node831, node247, .empty, .empty]

private def node833 : MidTree 4 := .split 0 14 node832 node249

private def node834 : MidTree 4 := .split 2 20 node3 node617

private def node835 : MidTree 4 := .split 1 16 node834 node1

private def node836 : MidTree 4 := .endState node835

private def node837 : MidTree 4 := .ask 5 ![.empty, node418, .empty, node836]

private def node838 : MidTree 4 := .endState node837

private def node839 : MidTree 4 := .ask 7 ![node838, node247, .empty, .empty]

private def node840 : MidTree 4 := .split 0 14 node839 node249

private def node841 : MidTree 4 := .split 2 25 node833 node840

private def node842 : MidTree 4 := .split 2 23 node379 node335

private def node843 : MidTree 4 := .split 3 8 node251 node842

private def node844 : MidTree 4 := .split 2 23 node383 node255

private def node845 : MidTree 4 := .split 3 8 node214 node844

private def node846 : MidTree 4 := .split 0 14 node843 node845

private def node847 : MidTree 4 := .split 2 25 node846 node367

private def node848 : MidTree 4 := .split 3 5 node214 node847

private def node849 : MidTree 4 := .split 2 20 node3 node848

private def node850 : MidTree 4 := .split 3 11 node849 node1

private def node851 : MidTree 4 := .endState node850

private def node852 : MidTree 4 := .ask 5 ![.empty, node851, .empty, node836]

private def node853 : MidTree 4 := .endState node852

private def node854 : MidTree 4 := .ask 7 ![node853, node285, .empty, .empty]

private def node855 : MidTree 4 := .split 0 14 node854 node249

private def node856 : MidTree 4 := .split 2 25 node669 node855

private def node857 : MidTree 4 := .split 3 2 node841 node856

private def node858 : MidTree 4 := .ask 5 ![.empty, node418, .empty, node620]

private def node859 : MidTree 4 := .endState node858

private def node860 : MidTree 4 := .ask 7 ![node859, node247, .empty, .empty]

private def node861 : MidTree 4 := .split 0 14 node860 node249

private def node862 : MidTree 4 := .split 3 2 node861 node673

private def node863 : MidTree 4 := .split 2 27 node857 node862

private def node864 : MidTree 4 := .split 0 12 node829 node863

private def node865 : MidTree 4 := .split 2 25 node217 node217

private def node866 : MidTree 4 := .split 3 6 node214 node865

private def node867 : MidTree 4 := .split 2 20 node3 node866

private def node868 : MidTree 4 := .split 3 13 node867 node1

private def node869 : MidTree 4 := .endState node868

private def node870 : MidTree 4 := .ask 5 ![.empty, node869, .empty, node836]

private def node871 : MidTree 4 := .endState node870

private def node872 : MidTree 4 := .ask 7 ![node871, node232, .empty, node2]

private def node873 : MidTree 4 := .split 0 14 node872 node249

private def node874 : MidTree 4 := .split 2 25 node740 node873

private def node875 : MidTree 4 := .split 2 23 node312 node312

private def node876 : MidTree 4 := .split 3 11 node875 node1

private def node877 : MidTree 4 := .split 2 23 node314 node314

private def node878 : MidTree 4 := .split 3 11 node877 node1

private def node879 : MidTree 4 := .split 0 14 node876 node878

private def node880 : MidTree 4 := .split 3 11 node320 node1

private def node881 : MidTree 4 := .split 0 14 node880 node610

private def node882 : MidTree 4 := .split 2 25 node879 node881

private def node883 : MidTree 4 := .split 3 7 node214 node882

private def node884 : MidTree 4 := .split 2 20 node3 node883

private def node885 : MidTree 4 := .split 3 14 node884 node1

private def node886 : MidTree 4 := .endState node885

private def node887 : MidTree 4 := .ask 5 ![.empty, node886, .empty, node836]

private def node888 : MidTree 4 := .endState node887

private def node889 : MidTree 4 := .ask 7 ![node888, node626, .empty, node2]

private def node890 : MidTree 4 := .split 0 14 node889 node249

private def node891 : MidTree 4 := .split 2 25 node675 node890

private def node892 : MidTree 4 := .split 3 7 node874 node891

private def node893 : MidTree 4 := .endState node721

private def node894 : MidTree 4 := .ask 7 ![node893, node232, .empty, node2]

private def node895 : MidTree 4 := .split 0 14 node894 node249

private def node896 : MidTree 4 := .split 3 7 node895 node678

private def node897 : MidTree 4 := .split 2 27 node892 node896

private def node898 : MidTree 4 := .split 0 12 node654 node897

private def node899 : MidTree 4 := .split 3 4 node864 node898

private def node900 : MidTree 4 := .split 2 23 node828 node899

private def node901 : MidTree 4 := .split 0 8 node763 node900

private def node902 : MidTree 4 := .split 0 15 node901 node683

private def node903 : MidTree 4 := .split 2 15 node0 node902

private def node904 : MidTree 4 := .endState node903

private def node905 : MidTree 4 := .ask 9 ![node605, node904, node6, .empty]

private def node906 : MidTree 4 := .endState node905

private def node907 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node906]

private def node908 : MidTree 4 := .split 1 14 node760 node907

private def node909 : MidTree 4 := .split 1 8 node16 node1

private def node910 : MidTree 4 := .split 3 15 node3 node909

private def node911 : MidTree 4 := .endState node910

private def node912 : MidTree 4 := .split 1 8 node20 node1

private def node913 : MidTree 4 := .split 2 14 node0 node912

private def node914 : MidTree 4 := .endState node913

private def node915 : MidTree 4 := .ask 10 ![.empty, .empty, node911, node914]

private def node916 : MidTree 4 := .split 1 10 node915 node1

private def node917 : MidTree 4 := .endState node916

private def node918 : MidTree 4 := .ask 8 ![node917, node2, node29, node6]

private def node919 : MidTree 4 := .split 0 15 node11 node918

private def node920 : MidTree 4 := .split 1 14 node919 node1

private def node921 : MidTree 4 := .endState node920

private def node922 : MidTree 4 := .ask 6 ![node10, node2, node921, .empty]

private def node923 : MidTree 4 := .endState node922

private def node924 : MidTree 4 := .ask 15 ![.empty, .empty, .empty, node923]

private def node925 : MidTree 4 := .split 2 15 node924 node759

private def node926 : MidTree 4 := .split 1 14 node925 node1

private def node927 : MidTree 4 := .split 3 15 node908 node926

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 15 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 15)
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
private theorem piece0 : checked node0 8 none ![(1,29),(0,14),(1,15),(0,15)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node10 5 (some (0,![(1,27),(0,29),(9,30),(23,30)])) ![(12,12),(0,29),(7,30),(21,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node2 5 (some (0,![(1,27),(0,29),(9,30),(23,30)])) ![(1,27),(12,12),(7,30),(21,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node11 5 none ![(1,14),(0,14),(12,12),(21,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node32 5 none ![(15,18),(0,3),(12,12),(21,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node12 5 none ![(15,16),(0,3),(12,12),(24,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node54 4 (some (0,![(13,21),(0,9),(7,17),(17,30)])) ![(16,16),(0,11),(5,19),(15,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece7 : checked node61 4 (some (0,![(13,21),(0,9),(7,17),(17,30)])) ![(13,21),(0,11),(16,16),(15,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece8 : checked node30 4 (some (0,![(13,21),(0,9),(7,17),(17,30)])) ![(13,21),(0,11),(5,19),(16,16)] := by decide

private theorem piece9 : checked node62 5 none ![(17,18),(0,3),(12,12),(24,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece6 (by decide) (by decide)
  · trivial
  · exact transfer piece7 (by decide) (by decide)
  · exact transfer piece8 (by decide) (by decide)

private theorem piece10 : checked node63 5 none ![(15,18),(0,3),(12,12),(24,25)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node64 5 none ![(15,18),(0,3),(12,12),(21,25)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece12 : checked node65 5 none ![(19,21),(0,3),(12,12),(21,25)] := by decide

private theorem piece13 : checked node66 5 none ![(15,21),(0,3),(12,12),(21,25)] := splitPiece (transfer piece11 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece14 : checked node77 5 none ![(15,18),(4,7),(12,12),(21,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece15 : checked node12 5 none ![(15,16),(4,7),(12,12),(24,25)] := by decide

set_option maxHeartbeats 0 in
private theorem piece16 : checked node93 3 (some (0,![(13,19),(0,13),(1,25),(7,30)])) ![(13,19),(0,15),(20,20),(5,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece17 : checked node96 3 (some (0,![(13,19),(0,13),(1,25),(7,30)])) ![(13,19),(0,15),(1,27),(20,20)] := by decide

private theorem piece18 : checked node97 4 none ![(16,16),(0,7),(5,19),(15,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece16 (by decide) (by decide)
  · exact transfer piece17 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece19 : checked node1 4 none ![(16,16),(8,15),(5,19),(15,30)] := by decide

private theorem piece20 : checked node98 4 none ![(16,16),(0,15),(5,19),(15,30)] := splitPiece (transfer piece18 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node99 4 (some (0,![(13,21),(0,13),(7,17),(17,30)])) ![(16,16),(0,15),(5,19),(15,30)] := endPiece (transfer piece20 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece22 : checked node61 4 (some (0,![(13,21),(0,13),(7,17),(17,30)])) ![(13,21),(0,15),(16,16),(15,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece23 : checked node30 4 (some (0,![(13,21),(0,13),(7,17),(17,30)])) ![(13,21),(0,15),(5,19),(16,16)] := by decide

private theorem piece24 : checked node100 5 none ![(17,18),(4,7),(12,12),(24,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece21 (by decide) (by decide)
  · trivial
  · exact transfer piece22 (by decide) (by decide)
  · exact transfer piece23 (by decide) (by decide)

private theorem piece25 : checked node101 5 none ![(15,18),(4,7),(12,12),(24,25)] := splitPiece (transfer piece15 (by decide) (by decide)) (transfer piece24 (by decide) (by decide))

private theorem piece26 : checked node102 5 none ![(15,18),(4,7),(12,12),(21,25)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece25 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece27 : checked node103 5 none ![(19,21),(4,7),(12,12),(21,25)] := by decide

private theorem piece28 : checked node104 5 none ![(15,21),(4,7),(12,12),(21,25)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node105 5 none ![(15,21),(0,7),(12,12),(21,25)] := splitPiece (transfer piece13 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece30 : checked node12 5 none ![(15,16),(0,3),(12,12),(26,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece31 : checked node3 3 none ![(13,19),(0,19),(20,20),(7,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node117 3 none ![(13,19),(0,4),(20,20),(19,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece33 : checked node125 3 none ![(13,19),(5,9),(20,20),(19,24)] := by decide

private theorem piece34 : checked node126 3 none ![(13,19),(0,9),(20,20),(19,24)] := splitPiece (transfer piece32 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece35 : checked node13 3 none ![(13,19),(0,9),(20,20),(25,30)] := by decide

private theorem piece36 : checked node127 3 none ![(13,19),(0,9),(20,20),(19,30)] := splitPiece (transfer piece34 (by decide) (by decide)) (transfer piece35 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece37 : checked node1 3 none ![(13,19),(10,19),(20,20),(19,30)] := by decide

private theorem piece38 : checked node128 3 none ![(13,19),(0,19),(20,20),(19,30)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece37 (by decide) (by decide))

private theorem piece39 : checked node129 3 none ![(13,19),(0,19),(20,20),(7,30)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

private theorem piece40 : checked node130 3 (some (0,![(13,19),(0,17),(1,25),(9,30)])) ![(13,19),(0,19),(20,20),(7,30)] := endPiece (transfer piece39 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece41 : checked node23 3 (some (0,![(13,19),(0,17),(1,25),(9,30)])) ![(13,19),(0,19),(1,27),(20,20)] := by decide

private theorem piece42 : checked node131 4 none ![(16,16),(0,11),(5,19),(17,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece40 (by decide) (by decide)
  · exact transfer piece41 (by decide) (by decide)

private theorem piece43 : checked node132 4 (some (0,![(13,21),(0,9),(7,17),(19,30)])) ![(16,16),(0,11),(5,19),(17,30)] := endPiece (transfer piece42 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece44 : checked node139 4 (some (0,![(13,21),(0,9),(7,17),(19,30)])) ![(13,21),(0,11),(16,16),(17,30)] := by decide

private theorem piece45 : checked node140 5 none ![(17,18),(0,3),(12,12),(26,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece43 (by decide) (by decide)
  · trivial
  · exact transfer piece44 (by decide) (by decide)
  · trivial

private theorem piece46 : checked node141 5 none ![(15,18),(0,3),(12,12),(26,28)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece45 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece47 : checked node152 5 none ![(15,18),(0,3),(12,12),(29,30)] := by decide

private theorem piece48 : checked node153 5 none ![(15,18),(0,3),(12,12),(26,30)] := splitPiece (transfer piece46 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

private theorem piece49 : checked node132 4 (some (0,![(15,25),(0,9),(7,17),(19,30)])) ![(16,16),(0,11),(5,19),(17,30)] := endPiece (transfer piece42 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece50 : checked node157 4 (some (0,![(15,25),(0,9),(7,17),(19,30)])) ![(15,25),(0,11),(16,16),(17,30)] := by decide

private theorem piece51 : checked node158 5 none ![(19,21),(0,3),(12,12),(26,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece49 (by decide) (by decide)
  · trivial
  · exact transfer piece50 (by decide) (by decide)
  · trivial

private theorem piece52 : checked node159 5 none ![(15,21),(0,3),(12,12),(26,30)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node12 5 none ![(15,16),(4,7),(12,12),(26,28)] := by decide

set_option maxHeartbeats 0 in
private theorem piece54 : checked node3 3 none ![(13,19),(0,15),(20,20),(7,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece55 : checked node166 3 none ![(13,19),(0,3),(20,20),(19,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece56 : checked node172 3 none ![(13,19),(4,7),(20,20),(19,24)] := by decide

private theorem piece57 : checked node173 3 none ![(13,19),(0,7),(20,20),(19,24)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece58 : checked node13 3 none ![(13,19),(0,7),(20,20),(25,30)] := by decide

private theorem piece59 : checked node174 3 none ![(13,19),(0,7),(20,20),(19,30)] := splitPiece (transfer piece57 (by decide) (by decide)) (transfer piece58 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece60 : checked node1 3 none ![(13,19),(8,15),(20,20),(19,30)] := by decide

private theorem piece61 : checked node175 3 none ![(13,19),(0,15),(20,20),(19,30)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

private theorem piece62 : checked node176 3 none ![(13,19),(0,15),(20,20),(7,30)] := splitPiece (transfer piece54 (by decide) (by decide)) (transfer piece61 (by decide) (by decide))

private theorem piece63 : checked node177 3 (some (0,![(13,19),(0,13),(1,25),(9,30)])) ![(13,19),(0,15),(20,20),(7,30)] := endPiece (transfer piece62 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece64 : checked node96 3 (some (0,![(13,19),(0,13),(1,25),(9,30)])) ![(13,19),(0,15),(1,27),(20,20)] := by decide

private theorem piece65 : checked node178 4 none ![(16,16),(0,7),(5,19),(17,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece63 (by decide) (by decide)
  · exact transfer piece64 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece66 : checked node1 4 none ![(16,16),(8,15),(5,19),(17,30)] := by decide

private theorem piece67 : checked node179 4 none ![(16,16),(0,15),(5,19),(17,30)] := splitPiece (transfer piece65 (by decide) (by decide)) (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node180 4 (some (0,![(13,21),(0,13),(7,17),(19,30)])) ![(16,16),(0,15),(5,19),(17,30)] := endPiece (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece69 : checked node139 4 (some (0,![(13,21),(0,13),(7,17),(19,30)])) ![(13,21),(0,15),(16,16),(17,30)] := by decide

private theorem piece70 : checked node181 5 none ![(17,18),(4,7),(12,12),(26,28)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece68 (by decide) (by decide)
  · trivial
  · exact transfer piece69 (by decide) (by decide)
  · trivial

private theorem piece71 : checked node182 5 none ![(15,18),(4,7),(12,12),(26,28)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece70 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece72 : checked node190 5 none ![(15,18),(4,7),(12,12),(29,30)] := by decide

private theorem piece73 : checked node191 5 none ![(15,18),(4,7),(12,12),(26,30)] := splitPiece (transfer piece71 (by decide) (by decide)) (transfer piece72 (by decide) (by decide))

private theorem piece74 : checked node180 4 (some (0,![(15,25),(0,13),(7,17),(19,30)])) ![(16,16),(0,15),(5,19),(17,30)] := endPiece (transfer piece67 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece75 : checked node157 4 (some (0,![(15,25),(0,13),(7,17),(19,30)])) ![(15,25),(0,15),(16,16),(17,30)] := by decide

private theorem piece76 : checked node192 5 none ![(19,21),(4,7),(12,12),(26,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece74 (by decide) (by decide)
  · trivial
  · exact transfer piece75 (by decide) (by decide)
  · trivial

private theorem piece77 : checked node193 5 none ![(15,21),(4,7),(12,12),(26,30)] := splitPiece (transfer piece73 (by decide) (by decide)) (transfer piece76 (by decide) (by decide))

private theorem piece78 : checked node194 5 none ![(15,21),(0,7),(12,12),(26,30)] := splitPiece (transfer piece52 (by decide) (by decide)) (transfer piece77 (by decide) (by decide))

private theorem piece79 : checked node195 5 none ![(15,21),(0,7),(12,12),(21,30)] := splitPiece (transfer piece29 (by decide) (by decide)) (transfer piece78 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece80 : checked node196 5 none ![(22,27),(0,7),(12,12),(21,30)] := by decide

private theorem piece81 : checked node197 5 none ![(15,27),(0,7),(12,12),(21,30)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece80 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece82 : checked node1 5 none ![(15,27),(8,14),(12,12),(21,30)] := by decide

private theorem piece83 : checked node198 5 none ![(15,27),(0,14),(12,12),(21,30)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

private theorem piece84 : checked node199 5 none ![(1,27),(0,14),(12,12),(21,30)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece85 : checked node1 5 none ![(1,27),(15,29),(12,12),(21,30)] := by decide

private theorem piece86 : checked node200 5 none ![(1,27),(0,29),(12,12),(21,30)] := splitPiece (transfer piece84 (by decide) (by decide)) (transfer piece85 (by decide) (by decide))

private theorem piece87 : checked node201 5 (some (0,![(1,27),(0,29),(9,30),(23,30)])) ![(1,27),(0,29),(12,12),(21,30)] := endPiece (transfer piece86 (by decide) (by decide))

private theorem piece88 : checked node202 6 none ![(1,23),(0,29),(15,29),(30,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece87 (by decide) (by decide)
  · trivial

private theorem piece89 : checked node203 6 (some (0,![(1,23),(0,27),(17,27),(0,30)])) ![(1,23),(0,29),(15,29),(30,30)] := endPiece (transfer piece88 (by decide) (by decide))

private theorem piece90 : checked node204 7 none ![(1,19),(0,21),(22,22),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece89 (by decide) (by decide)

private theorem piece91 : checked node205 7 (some (0,![(1,19),(0,19),(11,30),(0,23)])) ![(1,19),(0,21),(22,22),(0,25)] := endPiece (transfer piece90 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece92 : checked node213 5 (some (0,![(9,15),(0,29),(1,30),(5,30)])) ![(9,15),(8,8),(1,30),(3,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece93 : checked node8 5 (some (0,![(9,15),(0,29),(1,30),(5,30)])) ![(9,15),(0,29),(8,8),(3,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece94 : checked node3 4 none ![(5,19),(20,20),(1,15),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece95 : checked node233 4 none ![(5,12),(20,20),(16,30),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece96 : checked node3 4 none ![(13,19),(20,20),(16,19),(0,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece97 : checked node250 4 none ![(13,16),(20,20),(20,23),(0,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece98 : checked node0 3 none ![(14,14),(13,27),(13,21),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece99 : checked node0 2 none ![(11,17),(10,10),(15,22),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece100 : checked node214 2 none ![(11,17),(10,10),(23,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece101 : checked node258 2 none ![(11,17),(10,10),(23,26),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece102 : checked node268 2 none ![(11,17),(10,10),(27,30),(6,11)] := by decide

private theorem piece103 : checked node269 2 none ![(11,17),(10,10),(23,30),(6,11)] := splitPiece (transfer piece101 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece104 : checked node270 2 none ![(11,17),(10,10),(23,30),(0,11)] := splitPiece (transfer piece100 (by decide) (by decide)) (transfer piece103 (by decide) (by decide))

private theorem piece105 : checked node271 2 none ![(11,17),(10,10),(15,30),(0,11)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece104 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece106 : checked node1 2 none ![(11,17),(10,10),(15,30),(12,23)] := by decide

private theorem piece107 : checked node272 2 none ![(11,17),(10,10),(15,30),(0,23)] := splitPiece (transfer piece105 (by decide) (by decide)) (transfer piece106 (by decide) (by decide))

private theorem piece108 : checked node273 2 (some (0,![(11,17),(7,29),(17,30),(0,21)])) ![(11,17),(10,10),(15,30),(0,23)] := endPiece (transfer piece107 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece109 : checked node276 2 (some (0,![(11,17),(7,29),(17,30),(0,21)])) ![(11,17),(5,29),(15,30),(10,10)] := by decide

private theorem piece110 : checked node277 3 none ![(14,14),(13,27),(22,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece108 (by decide) (by decide)
  · trivial
  · exact transfer piece109 (by decide) (by decide)

private theorem piece111 : checked node278 3 none ![(14,14),(13,27),(13,30),(0,13)] := splitPiece (transfer piece98 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node279 3 (some (0,![(9,17),(15,25),(15,29),(0,11)])) ![(14,14),(13,27),(13,30),(0,13)] := endPiece (transfer piece111 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece113 : checked node285 3 (some (0,![(9,17),(15,25),(15,29),(0,11)])) ![(9,17),(14,14),(13,30),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece114 : checked node6 3 (some (0,![(9,17),(15,25),(15,29),(0,11)])) ![(9,17),(13,27),(14,14),(0,13)] := by decide

private theorem piece115 : checked node286 4 none ![(13,14),(20,20),(20,23),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece112 (by decide) (by decide)
  · exact transfer piece113 (by decide) (by decide)
  · exact transfer piece114 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece116 : checked node249 4 none ![(15,16),(20,20),(20,23),(3,4)] := by decide

private theorem piece117 : checked node287 4 none ![(13,16),(20,20),(20,23),(3,4)] := splitPiece (transfer piece115 (by decide) (by decide)) (transfer piece116 (by decide) (by decide))

private theorem piece118 : checked node288 4 none ![(13,16),(20,20),(20,23),(0,4)] := splitPiece (transfer piece97 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece119 : checked node249 4 none ![(17,19),(20,20),(20,23),(0,4)] := by decide

private theorem piece120 : checked node289 4 none ![(13,19),(20,20),(20,23),(0,4)] := splitPiece (transfer piece118 (by decide) (by decide)) (transfer piece119 (by decide) (by decide))

private theorem piece121 : checked node290 4 none ![(13,19),(20,20),(16,23),(0,4)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece120 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece122 : checked node300 4 none ![(13,19),(20,20),(16,23),(5,8)] := by decide

private theorem piece123 : checked node301 4 none ![(13,19),(20,20),(16,23),(0,8)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece122 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece124 : checked node311 4 none ![(13,16),(20,20),(24,27),(0,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece125 : checked node332 3 none ![(14,14),(13,20),(17,23),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece126 : checked node3 3 none ![(14,14),(13,16),(17,20),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece127 : checked node0 2 none ![(11,17),(10,10),(13,21),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece128 : checked node214 2 none ![(11,17),(10,10),(22,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece129 : checked node342 2 none ![(11,17),(10,10),(22,26),(6,11)] := by decide

private theorem piece130 : checked node343 2 none ![(11,17),(10,10),(22,30),(6,11)] := splitPiece (transfer piece129 (by decide) (by decide)) (transfer piece102 (by decide) (by decide))

private theorem piece131 : checked node344 2 none ![(11,17),(10,10),(22,30),(0,11)] := splitPiece (transfer piece128 (by decide) (by decide)) (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node345 2 none ![(11,17),(10,10),(13,30),(0,11)] := splitPiece (transfer piece127 (by decide) (by decide)) (transfer piece131 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece133 : checked node1 2 none ![(11,17),(10,10),(13,30),(12,23)] := by decide

private theorem piece134 : checked node346 2 none ![(11,17),(10,10),(13,30),(0,23)] := splitPiece (transfer piece132 (by decide) (by decide)) (transfer piece133 (by decide) (by decide))

private theorem piece135 : checked node347 2 (some (0,![(11,17),(7,21),(15,29),(0,21)])) ![(11,17),(10,10),(13,30),(0,23)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece136 : checked node349 2 (some (0,![(11,17),(7,21),(15,29),(0,21)])) ![(11,17),(5,23),(13,30),(10,10)] := by decide

private theorem piece137 : checked node350 3 none ![(14,14),(13,16),(21,23),(7,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece135 (by decide) (by decide)
  · trivial
  · exact transfer piece136 (by decide) (by decide)

private theorem piece138 : checked node351 3 none ![(14,14),(13,16),(17,23),(7,13)] := splitPiece (transfer piece126 (by decide) (by decide)) (transfer piece137 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece139 : checked node3 2 none ![(11,17),(10,10),(9,19),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece140 : checked node214 2 none ![(11,17),(10,10),(20,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node357 2 none ![(11,17),(10,10),(20,25),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node367 2 none ![(11,17),(10,10),(26,30),(6,11)] := by decide

private theorem piece143 : checked node368 2 none ![(11,17),(10,10),(20,30),(6,11)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece142 (by decide) (by decide))

private theorem piece144 : checked node369 2 none ![(11,17),(10,10),(20,30),(0,11)] := splitPiece (transfer piece140 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

private theorem piece145 : checked node370 2 none ![(11,17),(10,10),(9,30),(0,11)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece144 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece146 : checked node1 2 none ![(11,17),(10,10),(9,30),(12,23)] := by decide

private theorem piece147 : checked node371 2 none ![(11,17),(10,10),(9,30),(0,23)] := splitPiece (transfer piece145 (by decide) (by decide)) (transfer piece146 (by decide) (by decide))

private theorem piece148 : checked node372 2 (some (0,![(11,17),(11,25),(11,29),(0,21)])) ![(11,17),(10,10),(9,30),(0,23)] := endPiece (transfer piece147 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece149 : checked node374 2 (some (0,![(11,17),(11,25),(11,29),(0,21)])) ![(11,17),(9,27),(10,10),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece150 : checked node2 2 (some (0,![(11,17),(11,25),(11,29),(0,21)])) ![(11,17),(9,27),(9,30),(10,10)] := by decide

private theorem piece151 : checked node375 3 none ![(14,14),(17,20),(17,23),(7,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece148 (by decide) (by decide)
  · exact transfer piece149 (by decide) (by decide)
  · exact transfer piece150 (by decide) (by decide)

private theorem piece152 : checked node376 3 none ![(14,14),(13,20),(17,23),(7,13)] := splitPiece (transfer piece138 (by decide) (by decide)) (transfer piece151 (by decide) (by decide))

private theorem piece153 : checked node377 3 none ![(14,14),(13,20),(17,23),(0,13)] := splitPiece (transfer piece125 (by decide) (by decide)) (transfer piece152 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece154 : checked node387 2 none ![(11,17),(10,10),(17,23),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece155 : checked node403 2 none ![(11,17),(10,10),(24,30),(0,11)] := by decide

private theorem piece156 : checked node404 2 none ![(11,17),(10,10),(17,30),(0,11)] := splitPiece (transfer piece154 (by decide) (by decide)) (transfer piece155 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece157 : checked node1 2 none ![(11,17),(10,10),(17,30),(12,23)] := by decide

private theorem piece158 : checked node405 2 none ![(11,17),(10,10),(17,30),(0,23)] := splitPiece (transfer piece156 (by decide) (by decide)) (transfer piece157 (by decide) (by decide))

private theorem piece159 : checked node406 2 (some (0,![(11,17),(7,25),(19,30),(0,21)])) ![(11,17),(10,10),(17,30),(0,23)] := endPiece (transfer piece158 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece160 : checked node409 2 (some (0,![(11,17),(7,25),(19,30),(0,21)])) ![(11,17),(5,27),(17,30),(10,10)] := by decide

private theorem piece161 : checked node410 3 none ![(14,14),(13,20),(24,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece159 (by decide) (by decide)
  · trivial
  · exact transfer piece160 (by decide) (by decide)

private theorem piece162 : checked node411 3 none ![(14,14),(13,20),(17,30),(0,13)] := splitPiece (transfer piece153 (by decide) (by decide)) (transfer piece161 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece163 : checked node412 3 none ![(14,14),(21,27),(17,30),(0,13)] := by decide

private theorem piece164 : checked node413 3 none ![(14,14),(13,27),(17,30),(0,13)] := splitPiece (transfer piece162 (by decide) (by decide)) (transfer piece163 (by decide) (by decide))

private theorem piece165 : checked node414 3 (some (0,![(9,17),(15,25),(19,30),(0,11)])) ![(14,14),(13,27),(17,30),(0,13)] := endPiece (transfer piece164 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece166 : checked node285 3 (some (0,![(9,17),(15,25),(19,30),(0,11)])) ![(9,17),(14,14),(17,30),(0,13)] := by decide

private theorem piece167 : checked node415 4 none ![(13,14),(20,20),(24,27),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece165 (by decide) (by decide)
  · exact transfer piece166 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece168 : checked node249 4 none ![(15,16),(20,20),(24,27),(3,4)] := by decide

private theorem piece169 : checked node416 4 none ![(13,16),(20,20),(24,27),(3,4)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

private theorem piece170 : checked node417 4 none ![(13,16),(20,20),(24,27),(0,4)] := splitPiece (transfer piece124 (by decide) (by decide)) (transfer piece169 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece171 : checked node422 4 none ![(13,16),(20,20),(28,30),(0,2)] := by decide

private theorem piece172 : checked node347 2 (some (0,![(11,17),(7,29),(15,30),(0,21)])) ![(11,17),(10,10),(13,30),(0,23)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece173 : checked node226 2 (some (0,![(11,17),(7,29),(15,30),(0,21)])) ![(11,17),(5,29),(13,30),(10,10)] := by decide

private theorem piece174 : checked node423 3 none ![(14,14),(13,27),(21,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece172 (by decide) (by decide)
  · trivial
  · exact transfer piece173 (by decide) (by decide)

private theorem piece175 : checked node424 3 (some (0,![(9,17),(15,25),(23,30),(0,11)])) ![(14,14),(13,27),(21,30),(0,13)] := endPiece (transfer piece174 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece176 : checked node285 3 (some (0,![(9,17),(15,25),(23,30),(0,11)])) ![(9,17),(14,14),(21,30),(0,13)] := by decide

private theorem piece177 : checked node425 4 none ![(13,14),(20,20),(28,30),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece175 (by decide) (by decide)
  · exact transfer piece176 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece178 : checked node249 4 none ![(15,16),(20,20),(28,30),(3,4)] := by decide

private theorem piece179 : checked node426 4 none ![(13,16),(20,20),(28,30),(3,4)] := splitPiece (transfer piece177 (by decide) (by decide)) (transfer piece178 (by decide) (by decide))

private theorem piece180 : checked node427 4 none ![(13,16),(20,20),(28,30),(0,4)] := splitPiece (transfer piece171 (by decide) (by decide)) (transfer piece179 (by decide) (by decide))

private theorem piece181 : checked node428 4 none ![(13,16),(20,20),(24,30),(0,4)] := splitPiece (transfer piece170 (by decide) (by decide)) (transfer piece180 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece182 : checked node249 4 none ![(17,19),(20,20),(24,30),(0,4)] := by decide

private theorem piece183 : checked node429 4 none ![(13,19),(20,20),(24,30),(0,4)] := splitPiece (transfer piece181 (by decide) (by decide)) (transfer piece182 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece184 : checked node3 2 none ![(11,17),(10,10),(9,19),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece185 : checked node214 2 none ![(11,17),(10,10),(20,30),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece186 : checked node435 2 none ![(11,17),(10,10),(20,25),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece187 : checked node443 2 none ![(11,17),(10,10),(26,30),(9,17)] := by decide

private theorem piece188 : checked node444 2 none ![(11,17),(10,10),(20,30),(9,17)] := splitPiece (transfer piece186 (by decide) (by decide)) (transfer piece187 (by decide) (by decide))

private theorem piece189 : checked node445 2 none ![(11,17),(10,10),(20,30),(0,17)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece188 (by decide) (by decide))

private theorem piece190 : checked node446 2 none ![(11,17),(10,10),(9,30),(0,17)] := splitPiece (transfer piece184 (by decide) (by decide)) (transfer piece189 (by decide) (by decide))

private theorem piece191 : checked node447 2 (some (0,![(11,17),(7,29),(11,30),(0,15)])) ![(11,17),(10,10),(9,30),(0,17)] := endPiece (transfer piece190 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece192 : checked node6 2 (some (0,![(11,17),(7,29),(11,30),(0,15)])) ![(11,17),(5,29),(10,10),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece193 : checked node307 2 (some (0,![(11,17),(7,29),(11,30),(0,15)])) ![(11,17),(5,29),(9,30),(10,10)] := by decide

private theorem piece194 : checked node448 3 none ![(14,14),(13,27),(17,30),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece191 (by decide) (by decide)
  · exact transfer piece192 (by decide) (by decide)
  · exact transfer piece193 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece195 : checked node3 3 none ![(14,14),(13,16),(17,20),(9,13)] := by decide

private theorem piece196 : checked node347 2 (some (0,![(11,17),(7,21),(15,29),(1,21)])) ![(11,17),(10,10),(13,30),(0,23)] := endPiece (transfer piece134 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece197 : checked node349 2 (some (0,![(11,17),(7,21),(15,29),(1,21)])) ![(11,17),(5,23),(13,30),(10,10)] := by decide

private theorem piece198 : checked node350 3 none ![(14,14),(13,16),(21,23),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece196 (by decide) (by decide)
  · trivial
  · exact transfer piece197 (by decide) (by decide)

private theorem piece199 : checked node351 3 none ![(14,14),(13,16),(17,23),(9,13)] := splitPiece (transfer piece195 (by decide) (by decide)) (transfer piece198 (by decide) (by decide))

private theorem piece200 : checked node372 2 (some (0,![(11,17),(11,25),(11,29),(1,21)])) ![(11,17),(10,10),(9,30),(0,23)] := endPiece (transfer piece147 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece201 : checked node374 2 (some (0,![(11,17),(11,25),(11,29),(1,21)])) ![(11,17),(9,27),(10,10),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece202 : checked node2 2 (some (0,![(11,17),(11,25),(11,29),(1,21)])) ![(11,17),(9,27),(9,30),(10,10)] := by decide

private theorem piece203 : checked node375 3 none ![(14,14),(17,20),(17,23),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece200 (by decide) (by decide)
  · exact transfer piece201 (by decide) (by decide)
  · exact transfer piece202 (by decide) (by decide)

private theorem piece204 : checked node376 3 none ![(14,14),(13,20),(17,23),(9,13)] := splitPiece (transfer piece199 (by decide) (by decide)) (transfer piece203 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece205 : checked node1 3 none ![(14,14),(13,20),(17,23),(14,17)] := by decide

private theorem piece206 : checked node449 3 none ![(14,14),(13,20),(17,23),(9,17)] := splitPiece (transfer piece204 (by decide) (by decide)) (transfer piece205 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece207 : checked node459 3 none ![(14,14),(13,20),(24,30),(9,17)] := by decide

private theorem piece208 : checked node460 3 none ![(14,14),(13,20),(17,30),(9,17)] := splitPiece (transfer piece206 (by decide) (by decide)) (transfer piece207 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece209 : checked node463 3 none ![(14,14),(21,27),(17,30),(9,17)] := by decide

private theorem piece210 : checked node464 3 none ![(14,14),(13,27),(17,30),(9,17)] := splitPiece (transfer piece208 (by decide) (by decide)) (transfer piece209 (by decide) (by decide))

private theorem piece211 : checked node465 3 none ![(14,14),(13,27),(17,30),(0,17)] := splitPiece (transfer piece194 (by decide) (by decide)) (transfer piece210 (by decide) (by decide))

private theorem piece212 : checked node466 3 (some (0,![(9,17),(15,25),(19,30),(0,15)])) ![(14,14),(13,27),(17,30),(0,17)] := endPiece (transfer piece211 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece213 : checked node232 3 (some (0,![(9,17),(15,25),(19,30),(0,15)])) ![(9,17),(14,14),(17,30),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece214 : checked node2 3 (some (0,![(9,17),(15,25),(19,30),(0,15)])) ![(9,17),(13,27),(17,30),(14,14)] := by decide

private theorem piece215 : checked node467 4 none ![(13,14),(20,20),(24,27),(5,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece212 (by decide) (by decide)
  · exact transfer piece213 (by decide) (by decide)
  · trivial
  · exact transfer piece214 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece216 : checked node249 4 none ![(15,16),(20,20),(24,27),(5,8)] := by decide

private theorem piece217 : checked node468 4 none ![(13,16),(20,20),(24,27),(5,8)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece216 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece218 : checked node471 4 none ![(13,16),(20,20),(28,30),(5,8)] := by decide

private theorem piece219 : checked node472 4 none ![(13,16),(20,20),(24,30),(5,8)] := splitPiece (transfer piece217 (by decide) (by decide)) (transfer piece218 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece220 : checked node249 4 none ![(17,19),(20,20),(24,30),(5,8)] := by decide

private theorem piece221 : checked node473 4 none ![(13,19),(20,20),(24,30),(5,8)] := splitPiece (transfer piece219 (by decide) (by decide)) (transfer piece220 (by decide) (by decide))

private theorem piece222 : checked node474 4 none ![(13,19),(20,20),(24,30),(0,8)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece221 (by decide) (by decide))

private theorem piece223 : checked node475 4 none ![(13,19),(20,20),(16,30),(0,8)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece222 (by decide) (by decide))

private theorem piece224 : checked node476 4 none ![(5,19),(20,20),(16,30),(0,8)] := splitPiece (transfer piece95 (by decide) (by decide)) (transfer piece223 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece225 : checked node0 3 none ![(14,14),(13,27),(9,19),(0,13)] := by decide

private theorem piece226 : checked node423 3 none ![(14,14),(13,27),(20,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece172 (by decide) (by decide)
  · trivial
  · exact transfer piece173 (by decide) (by decide)

private theorem piece227 : checked node477 3 none ![(14,14),(13,27),(9,30),(0,13)] := splitPiece (transfer piece225 (by decide) (by decide)) (transfer piece226 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece228 : checked node1 3 none ![(14,14),(13,27),(9,30),(14,27)] := by decide

private theorem piece229 : checked node478 3 none ![(14,14),(13,27),(9,30),(0,27)] := splitPiece (transfer piece227 (by decide) (by decide)) (transfer piece228 (by decide) (by decide))

private theorem piece230 : checked node479 3 (some (0,![(1,15),(15,25),(11,30),(1,25)])) ![(14,14),(13,27),(9,30),(0,27)] := endPiece (transfer piece229 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece231 : checked node482 3 (some (0,![(1,15),(15,25),(11,30),(1,25)])) ![(1,15),(14,14),(9,30),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece232 : checked node462 3 (some (0,![(1,15),(15,25),(11,30),(1,25)])) ![(1,15),(13,27),(14,14),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece233 : checked node2 3 (some (0,![(1,15),(15,25),(11,30),(1,25)])) ![(1,15),(13,27),(9,30),(14,14)] := by decide

private theorem piece234 : checked node483 4 none ![(5,12),(20,20),(16,30),(9,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece230 (by decide) (by decide)
  · exact transfer piece231 (by decide) (by decide)
  · exact transfer piece232 (by decide) (by decide)
  · exact transfer piece233 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece235 : checked node496 4 none ![(13,19),(20,20),(16,23),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece236 : checked node504 4 none ![(13,16),(20,20),(24,27),(9,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece237 : checked node519 3 (some (0,![(9,17),(15,25),(23,30),(1,19)])) ![(14,14),(13,27),(21,30),(0,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece238 : checked node482 3 (some (0,![(9,17),(15,25),(23,30),(1,19)])) ![(9,17),(14,14),(21,30),(0,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece239 : checked node2 3 (some (0,![(9,17),(15,25),(23,30),(1,19)])) ![(9,17),(13,27),(21,30),(14,14)] := by decide

private theorem piece240 : checked node520 4 none ![(13,14),(20,20),(28,30),(9,11)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece237 (by decide) (by decide)
  · exact transfer piece238 (by decide) (by decide)
  · trivial
  · exact transfer piece239 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece241 : checked node249 4 none ![(15,16),(20,20),(28,30),(9,11)] := by decide

private theorem piece242 : checked node521 4 none ![(13,16),(20,20),(28,30),(9,11)] := splitPiece (transfer piece240 (by decide) (by decide)) (transfer piece241 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece243 : checked node1 4 none ![(13,16),(20,20),(28,30),(12,13)] := by decide

private theorem piece244 : checked node522 4 none ![(13,16),(20,20),(28,30),(9,13)] := splitPiece (transfer piece242 (by decide) (by decide)) (transfer piece243 (by decide) (by decide))

private theorem piece245 : checked node523 4 none ![(13,16),(20,20),(24,30),(9,13)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece244 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece246 : checked node249 4 none ![(17,19),(20,20),(24,30),(9,13)] := by decide

private theorem piece247 : checked node524 4 none ![(13,19),(20,20),(24,30),(9,13)] := splitPiece (transfer piece245 (by decide) (by decide)) (transfer piece246 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece248 : checked node1 4 none ![(13,19),(20,20),(24,30),(14,17)] := by decide

private theorem piece249 : checked node525 4 none ![(13,19),(20,20),(24,30),(9,17)] := splitPiece (transfer piece247 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

private theorem piece250 : checked node526 4 none ![(13,19),(20,20),(16,30),(9,17)] := splitPiece (transfer piece235 (by decide) (by decide)) (transfer piece249 (by decide) (by decide))

private theorem piece251 : checked node527 4 none ![(5,19),(20,20),(16,30),(9,17)] := splitPiece (transfer piece234 (by decide) (by decide)) (transfer piece250 (by decide) (by decide))

private theorem piece252 : checked node528 4 none ![(5,19),(20,20),(16,30),(0,17)] := splitPiece (transfer piece224 (by decide) (by decide)) (transfer piece251 (by decide) (by decide))

private theorem piece253 : checked node529 4 none ![(5,19),(20,20),(1,30),(0,17)] := splitPiece (transfer piece94 (by decide) (by decide)) (transfer piece252 (by decide) (by decide))

private theorem piece254 : checked node530 4 (some (0,![(5,19),(0,29),(1,30),(1,15)])) ![(5,19),(20,20),(1,30),(0,17)] := endPiece (transfer piece253 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece255 : checked node6 4 (some (0,![(5,19),(0,29),(1,30),(1,15)])) ![(5,19),(0,29),(20,20),(0,17)] := by decide

private theorem piece256 : checked node531 5 none ![(9,15),(0,29),(1,30),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece254 (by decide) (by decide)
  · exact transfer piece255 (by decide) (by decide)
  · trivial

private theorem piece257 : checked node532 5 (some (0,![(9,15),(0,29),(1,30),(5,30)])) ![(9,15),(0,29),(1,30),(8,8)] := endPiece (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node533 6 none ![(12,12),(0,29),(1,30),(13,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece92 (by decide) (by decide)
  · exact transfer piece93 (by decide) (by decide)
  · exact transfer piece257 (by decide) (by decide)

private theorem piece259 : checked node534 6 (some (0,![(1,23),(0,27),(3,30),(15,29)])) ![(12,12),(0,29),(1,30),(13,30)] := endPiece (transfer piece258 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece260 : checked node2 6 (some (0,![(1,23),(0,27),(3,30),(15,29)])) ![(1,23),(12,12),(1,30),(13,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece261 : checked node537 6 none ![(1,12),(0,14),(12,12),(13,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece262 : checked node544 6 none ![(13,18),(0,7),(12,12),(13,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece263 : checked node3 5 none ![(16,16),(0,15),(5,19),(3,16)] := by decide

set_option maxHeartbeats 0 in
private theorem piece264 : checked node3 4 none ![(13,19),(0,15),(20,20),(7,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece265 : checked node166 4 none ![(13,19),(0,3),(20,20),(19,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece266 : checked node172 4 none ![(13,19),(4,7),(20,20),(19,24)] := by decide

private theorem piece267 : checked node173 4 none ![(13,19),(0,7),(20,20),(19,24)] := splitPiece (transfer piece265 (by decide) (by decide)) (transfer piece266 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece268 : checked node13 4 none ![(13,19),(0,7),(20,20),(25,30)] := by decide

private theorem piece269 : checked node174 4 none ![(13,19),(0,7),(20,20),(19,30)] := splitPiece (transfer piece267 (by decide) (by decide)) (transfer piece268 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece270 : checked node1 4 none ![(13,19),(8,15),(20,20),(19,30)] := by decide

private theorem piece271 : checked node175 4 none ![(13,19),(0,15),(20,20),(19,30)] := splitPiece (transfer piece269 (by decide) (by decide)) (transfer piece270 (by decide) (by decide))

private theorem piece272 : checked node176 4 none ![(13,19),(0,15),(20,20),(7,30)] := splitPiece (transfer piece264 (by decide) (by decide)) (transfer piece271 (by decide) (by decide))

private theorem piece273 : checked node177 4 (some (0,![(13,19),(0,13),(1,25),(9,30)])) ![(13,19),(0,15),(20,20),(7,30)] := endPiece (transfer piece272 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece274 : checked node96 4 (some (0,![(13,19),(0,13),(1,25),(9,30)])) ![(13,19),(0,15),(1,27),(20,20)] := by decide

private theorem piece275 : checked node178 5 none ![(16,16),(0,7),(5,19),(17,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece273 (by decide) (by decide)
  · exact transfer piece274 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece276 : checked node1 5 none ![(16,16),(8,15),(5,19),(17,30)] := by decide

private theorem piece277 : checked node179 5 none ![(16,16),(0,15),(5,19),(17,30)] := splitPiece (transfer piece275 (by decide) (by decide)) (transfer piece276 (by decide) (by decide))

private theorem piece278 : checked node545 5 none ![(16,16),(0,15),(5,19),(3,30)] := splitPiece (transfer piece263 (by decide) (by decide)) (transfer piece277 (by decide) (by decide))

private theorem piece279 : checked node546 5 (some (0,![(15,27),(0,13),(7,17),(5,29)])) ![(16,16),(0,15),(5,19),(3,30)] := endPiece (transfer piece278 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece280 : checked node29 5 (some (0,![(15,27),(0,13),(7,17),(5,29)])) ![(15,27),(0,15),(16,16),(3,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece281 : checked node6 5 (some (0,![(15,27),(0,13),(7,17),(5,29)])) ![(15,27),(0,15),(5,19),(16,16)] := by decide

private theorem piece282 : checked node547 6 none ![(19,23),(0,7),(12,12),(13,21)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece279 (by decide) (by decide)
  · trivial
  · exact transfer piece280 (by decide) (by decide)
  · exact transfer piece281 (by decide) (by decide)

private theorem piece283 : checked node548 6 none ![(13,23),(0,7),(12,12),(13,21)] := splitPiece (transfer piece262 (by decide) (by decide)) (transfer piece282 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece284 : checked node1 6 none ![(13,23),(8,14),(12,12),(13,21)] := by decide

private theorem piece285 : checked node549 6 none ![(13,23),(0,14),(12,12),(13,21)] := splitPiece (transfer piece283 (by decide) (by decide)) (transfer piece284 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece286 : checked node562 6 none ![(13,18),(0,3),(12,12),(22,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece287 : checked node12 6 none ![(13,15),(4,7),(12,12),(22,26)] := by decide

set_option maxHeartbeats 0 in
private theorem piece288 : checked node569 5 none ![(16,16),(0,15),(5,19),(13,21)] := by decide

set_option maxHeartbeats 0 in
private theorem piece289 : checked node580 5 none ![(16,16),(0,15),(5,19),(22,30)] := by decide

private theorem piece290 : checked node581 5 none ![(16,16),(0,15),(5,19),(13,30)] := splitPiece (transfer piece288 (by decide) (by decide)) (transfer piece289 (by decide) (by decide))

private theorem piece291 : checked node582 5 (some (0,![(13,21),(0,13),(7,17),(15,30)])) ![(16,16),(0,15),(5,19),(13,30)] := endPiece (transfer piece290 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece292 : checked node560 5 (some (0,![(13,21),(0,13),(7,17),(15,30)])) ![(13,21),(0,15),(16,16),(13,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece293 : checked node30 5 (some (0,![(13,21),(0,13),(7,17),(15,30)])) ![(13,21),(0,15),(5,19),(16,16)] := by decide

private theorem piece294 : checked node583 6 none ![(16,18),(4,7),(12,12),(22,26)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece291 (by decide) (by decide)
  · trivial
  · exact transfer piece292 (by decide) (by decide)
  · exact transfer piece293 (by decide) (by decide)

private theorem piece295 : checked node584 6 none ![(13,18),(4,7),(12,12),(22,26)] := splitPiece (transfer piece287 (by decide) (by decide)) (transfer piece294 (by decide) (by decide))

private theorem piece296 : checked node585 6 none ![(13,18),(0,7),(12,12),(22,26)] := splitPiece (transfer piece286 (by decide) (by decide)) (transfer piece295 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece297 : checked node12 6 none ![(13,15),(0,3),(12,12),(27,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece298 : checked node3 4 none ![(13,19),(0,19),(20,20),(7,18)] := by decide

set_option maxHeartbeats 0 in
private theorem piece299 : checked node117 4 none ![(13,19),(0,4),(20,20),(19,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece300 : checked node125 4 none ![(13,19),(5,9),(20,20),(19,24)] := by decide

private theorem piece301 : checked node126 4 none ![(13,19),(0,9),(20,20),(19,24)] := splitPiece (transfer piece299 (by decide) (by decide)) (transfer piece300 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece302 : checked node13 4 none ![(13,19),(0,9),(20,20),(25,30)] := by decide

private theorem piece303 : checked node127 4 none ![(13,19),(0,9),(20,20),(19,30)] := splitPiece (transfer piece301 (by decide) (by decide)) (transfer piece302 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece304 : checked node1 4 none ![(13,19),(10,19),(20,20),(19,30)] := by decide

private theorem piece305 : checked node128 4 none ![(13,19),(0,19),(20,20),(19,30)] := splitPiece (transfer piece303 (by decide) (by decide)) (transfer piece304 (by decide) (by decide))

private theorem piece306 : checked node129 4 none ![(13,19),(0,19),(20,20),(7,30)] := splitPiece (transfer piece298 (by decide) (by decide)) (transfer piece305 (by decide) (by decide))

private theorem piece307 : checked node130 4 (some (0,![(13,19),(0,17),(1,25),(9,30)])) ![(13,19),(0,19),(20,20),(7,30)] := endPiece (transfer piece306 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece308 : checked node23 4 (some (0,![(13,19),(0,17),(1,25),(9,30)])) ![(13,19),(0,19),(1,27),(20,20)] := by decide

private theorem piece309 : checked node131 5 none ![(16,16),(0,11),(5,19),(17,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece307 (by decide) (by decide)
  · exact transfer piece308 (by decide) (by decide)

private theorem piece310 : checked node132 5 (some (0,![(13,21),(0,9),(7,17),(19,30)])) ![(16,16),(0,11),(5,19),(17,30)] := endPiece (transfer piece309 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece311 : checked node139 5 (some (0,![(13,21),(0,9),(7,17),(19,30)])) ![(13,21),(0,11),(16,16),(17,30)] := by decide

private theorem piece312 : checked node140 6 none ![(16,18),(0,3),(12,12),(27,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece310 (by decide) (by decide)
  · trivial
  · exact transfer piece311 (by decide) (by decide)
  · trivial

private theorem piece313 : checked node586 6 none ![(13,18),(0,3),(12,12),(27,30)] := splitPiece (transfer piece297 (by decide) (by decide)) (transfer piece312 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece314 : checked node12 6 none ![(13,15),(4,7),(12,12),(27,30)] := by decide

private theorem piece315 : checked node180 5 (some (0,![(13,21),(0,13),(7,17),(19,30)])) ![(16,16),(0,15),(5,19),(17,30)] := endPiece (transfer piece277 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece316 : checked node139 5 (some (0,![(13,21),(0,13),(7,17),(19,30)])) ![(13,21),(0,15),(16,16),(17,30)] := by decide

private theorem piece317 : checked node181 6 none ![(16,18),(4,7),(12,12),(27,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece315 (by decide) (by decide)
  · trivial
  · exact transfer piece316 (by decide) (by decide)
  · trivial

private theorem piece318 : checked node587 6 none ![(13,18),(4,7),(12,12),(27,30)] := splitPiece (transfer piece314 (by decide) (by decide)) (transfer piece317 (by decide) (by decide))

private theorem piece319 : checked node588 6 none ![(13,18),(0,7),(12,12),(27,30)] := splitPiece (transfer piece313 (by decide) (by decide)) (transfer piece318 (by decide) (by decide))

private theorem piece320 : checked node589 6 none ![(13,18),(0,7),(12,12),(22,30)] := splitPiece (transfer piece296 (by decide) (by decide)) (transfer piece319 (by decide) (by decide))

private theorem piece321 : checked node582 5 (some (0,![(15,27),(0,13),(7,17),(15,30)])) ![(16,16),(0,15),(5,19),(13,30)] := endPiece (transfer piece290 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece322 : checked node560 5 (some (0,![(15,27),(0,13),(7,17),(15,30)])) ![(15,27),(0,15),(16,16),(13,30)] := by decide

set_option maxHeartbeats 0 in
private theorem piece323 : checked node6 5 (some (0,![(15,27),(0,13),(7,17),(15,30)])) ![(15,27),(0,15),(5,19),(16,16)] := by decide

private theorem piece324 : checked node590 6 none ![(19,23),(0,7),(12,12),(22,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece321 (by decide) (by decide)
  · trivial
  · exact transfer piece322 (by decide) (by decide)
  · exact transfer piece323 (by decide) (by decide)

private theorem piece325 : checked node591 6 none ![(13,23),(0,7),(12,12),(22,30)] := splitPiece (transfer piece320 (by decide) (by decide)) (transfer piece324 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece326 : checked node1 6 none ![(13,23),(8,14),(12,12),(22,30)] := by decide

private theorem piece327 : checked node592 6 none ![(13,23),(0,14),(12,12),(22,30)] := splitPiece (transfer piece325 (by decide) (by decide)) (transfer piece326 (by decide) (by decide))

private theorem piece328 : checked node593 6 none ![(13,23),(0,14),(12,12),(13,30)] := splitPiece (transfer piece285 (by decide) (by decide)) (transfer piece327 (by decide) (by decide))

private theorem piece329 : checked node594 6 none ![(1,23),(0,14),(12,12),(13,30)] := splitPiece (transfer piece261 (by decide) (by decide)) (transfer piece328 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece330 : checked node1 6 none ![(1,23),(15,29),(12,12),(13,30)] := by decide

private theorem piece331 : checked node595 6 none ![(1,23),(0,29),(12,12),(13,30)] := splitPiece (transfer piece329 (by decide) (by decide)) (transfer piece330 (by decide) (by decide))

private theorem piece332 : checked node596 6 (some (0,![(1,23),(0,27),(3,30),(15,29)])) ![(1,23),(0,29),(12,12),(13,30)] := endPiece (transfer piece331 (by decide) (by decide))

private theorem piece333 : checked node597 7 none ![(1,19),(0,21),(9,30),(22,22)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece259 (by decide) (by decide)
  · exact transfer piece260 (by decide) (by decide)
  · exact transfer piece332 (by decide) (by decide)
  · trivial

private theorem piece334 : checked node598 7 (some (0,![(1,19),(0,19),(11,30),(0,23)])) ![(1,19),(0,21),(9,30),(22,22)] := endPiece (transfer piece333 (by decide) (by decide))

private theorem piece335 : checked node599 8 none ![(1,15),(0,14),(16,30),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece91 (by decide) (by decide)
  · exact transfer piece334 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece336 : checked node605 5 (some (0,![(5,29),(0,21),(1,30),(0,7)])) ![(18,18),(0,23),(1,30),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece337 : checked node0 5 none ![(5,29),(18,18),(1,15),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece338 : checked node623 4 (some (0,![(1,15),(13,23),(11,29),(0,17)])) ![(14,14),(11,25),(9,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece339 : checked node626 4 (some (0,![(1,15),(13,23),(11,29),(0,17)])) ![(1,15),(14,14),(9,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece340 : checked node6 4 (some (0,![(1,15),(13,23),(11,29),(0,17)])) ![(1,15),(11,25),(14,14),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece341 : checked node2 4 (some (0,![(1,15),(13,23),(11,29),(0,17)])) ![(1,15),(11,25),(9,30),(14,14)] := by decide

private theorem piece342 : checked node627 5 none ![(5,11),(18,18),(16,23),(0,9)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece338 (by decide) (by decide)
  · exact transfer piece339 (by decide) (by decide)
  · exact transfer piece340 (by decide) (by decide)
  · exact transfer piece341 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece343 : checked node3 5 none ![(12,17),(18,18),(16,19),(0,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece344 : checked node0 4 none ![(14,14),(11,25),(13,21),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece345 : checked node0 3 none ![(11,17),(10,10),(15,22),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece346 : checked node214 3 none ![(11,17),(10,10),(23,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece347 : checked node258 3 none ![(11,17),(10,10),(23,26),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece348 : checked node268 3 none ![(11,17),(10,10),(27,30),(6,11)] := by decide

private theorem piece349 : checked node269 3 none ![(11,17),(10,10),(23,30),(6,11)] := splitPiece (transfer piece347 (by decide) (by decide)) (transfer piece348 (by decide) (by decide))

private theorem piece350 : checked node270 3 none ![(11,17),(10,10),(23,30),(0,11)] := splitPiece (transfer piece346 (by decide) (by decide)) (transfer piece349 (by decide) (by decide))

private theorem piece351 : checked node271 3 none ![(11,17),(10,10),(15,30),(0,11)] := splitPiece (transfer piece345 (by decide) (by decide)) (transfer piece350 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece352 : checked node1 3 none ![(11,17),(10,10),(15,30),(12,23)] := by decide

private theorem piece353 : checked node272 3 none ![(11,17),(10,10),(15,30),(0,23)] := splitPiece (transfer piece351 (by decide) (by decide)) (transfer piece352 (by decide) (by decide))

private theorem piece354 : checked node273 3 (some (0,![(11,17),(5,29),(17,30),(0,21)])) ![(11,17),(10,10),(15,30),(0,23)] := endPiece (transfer piece353 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece355 : checked node630 3 (some (0,![(11,17),(5,29),(17,30),(0,21)])) ![(11,17),(3,29),(15,30),(10,10)] := by decide

private theorem piece356 : checked node631 4 none ![(14,14),(11,25),(22,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece354 (by decide) (by decide)
  · trivial
  · exact transfer piece355 (by decide) (by decide)

private theorem piece357 : checked node632 4 none ![(14,14),(11,25),(13,30),(0,13)] := splitPiece (transfer piece344 (by decide) (by decide)) (transfer piece356 (by decide) (by decide))

private theorem piece358 : checked node633 4 (some (0,![(9,17),(13,23),(15,29),(0,11)])) ![(14,14),(11,25),(13,30),(0,13)] := endPiece (transfer piece357 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece359 : checked node285 4 (some (0,![(9,17),(13,23),(15,29),(0,11)])) ![(9,17),(14,14),(13,30),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece360 : checked node6 4 (some (0,![(9,17),(13,23),(15,29),(0,11)])) ![(9,17),(11,25),(14,14),(0,13)] := by decide

private theorem piece361 : checked node634 5 none ![(12,14),(18,18),(20,23),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece358 (by decide) (by decide)
  · exact transfer piece359 (by decide) (by decide)
  · exact transfer piece360 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece362 : checked node249 5 none ![(15,17),(18,18),(20,23),(0,4)] := by decide

private theorem piece363 : checked node635 5 none ![(12,17),(18,18),(20,23),(0,4)] := splitPiece (transfer piece361 (by decide) (by decide)) (transfer piece362 (by decide) (by decide))

private theorem piece364 : checked node636 5 none ![(12,17),(18,18),(16,23),(0,4)] := splitPiece (transfer piece343 (by decide) (by decide)) (transfer piece363 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece365 : checked node645 5 none ![(12,17),(18,18),(16,23),(5,9)] := by decide

private theorem piece366 : checked node646 5 none ![(12,17),(18,18),(16,23),(0,9)] := splitPiece (transfer piece364 (by decide) (by decide)) (transfer piece365 (by decide) (by decide))

private theorem piece367 : checked node647 5 none ![(5,17),(18,18),(16,23),(0,9)] := splitPiece (transfer piece342 (by decide) (by decide)) (transfer piece366 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece368 : checked node654 5 none ![(5,11),(18,18),(24,30),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece369 : checked node655 4 none ![(14,14),(11,18),(17,23),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece370 : checked node451 4 none ![(14,14),(11,14),(17,23),(7,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece371 : checked node3 3 none ![(11,17),(10,10),(9,19),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece372 : checked node214 3 none ![(11,17),(10,10),(20,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece373 : checked node357 3 none ![(11,17),(10,10),(20,25),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece374 : checked node367 3 none ![(11,17),(10,10),(26,30),(6,11)] := by decide

private theorem piece375 : checked node368 3 none ![(11,17),(10,10),(20,30),(6,11)] := splitPiece (transfer piece373 (by decide) (by decide)) (transfer piece374 (by decide) (by decide))

private theorem piece376 : checked node369 3 none ![(11,17),(10,10),(20,30),(0,11)] := splitPiece (transfer piece372 (by decide) (by decide)) (transfer piece375 (by decide) (by decide))

private theorem piece377 : checked node370 3 none ![(11,17),(10,10),(9,30),(0,11)] := splitPiece (transfer piece371 (by decide) (by decide)) (transfer piece376 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece378 : checked node1 3 none ![(11,17),(10,10),(9,30),(12,23)] := by decide

private theorem piece379 : checked node371 3 none ![(11,17),(10,10),(9,30),(0,23)] := splitPiece (transfer piece377 (by decide) (by decide)) (transfer piece378 (by decide) (by decide))

private theorem piece380 : checked node372 3 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(10,10),(9,30),(0,23)] := endPiece (transfer piece379 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece381 : checked node656 3 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(7,25),(10,10),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece382 : checked node660 3 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(7,25),(9,30),(10,10)] := by decide

private theorem piece383 : checked node661 4 none ![(14,14),(15,18),(17,23),(7,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece380 (by decide) (by decide)
  · exact transfer piece381 (by decide) (by decide)
  · exact transfer piece382 (by decide) (by decide)

private theorem piece384 : checked node662 4 none ![(14,14),(11,18),(17,23),(7,13)] := splitPiece (transfer piece370 (by decide) (by decide)) (transfer piece383 (by decide) (by decide))

private theorem piece385 : checked node663 4 none ![(14,14),(11,18),(17,23),(0,13)] := splitPiece (transfer piece369 (by decide) (by decide)) (transfer piece384 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece386 : checked node387 3 none ![(11,17),(10,10),(17,23),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece387 : checked node403 3 none ![(11,17),(10,10),(24,30),(0,11)] := by decide

private theorem piece388 : checked node404 3 none ![(11,17),(10,10),(17,30),(0,11)] := splitPiece (transfer piece386 (by decide) (by decide)) (transfer piece387 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece389 : checked node1 3 none ![(11,17),(10,10),(17,30),(12,23)] := by decide

private theorem piece390 : checked node405 3 none ![(11,17),(10,10),(17,30),(0,23)] := splitPiece (transfer piece388 (by decide) (by decide)) (transfer piece389 (by decide) (by decide))

private theorem piece391 : checked node406 3 (some (0,![(11,17),(5,23),(19,30),(0,21)])) ![(11,17),(10,10),(17,30),(0,23)] := endPiece (transfer piece390 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece392 : checked node349 3 (some (0,![(11,17),(5,23),(19,30),(0,21)])) ![(11,17),(3,25),(17,30),(10,10)] := by decide

private theorem piece393 : checked node664 4 none ![(14,14),(11,18),(24,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece391 (by decide) (by decide)
  · trivial
  · exact transfer piece392 (by decide) (by decide)

private theorem piece394 : checked node665 4 none ![(14,14),(11,18),(17,30),(0,13)] := splitPiece (transfer piece385 (by decide) (by decide)) (transfer piece393 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece395 : checked node412 4 none ![(14,14),(19,25),(17,30),(0,13)] := by decide

private theorem piece396 : checked node666 4 none ![(14,14),(11,25),(17,30),(0,13)] := splitPiece (transfer piece394 (by decide) (by decide)) (transfer piece395 (by decide) (by decide))

private theorem piece397 : checked node667 4 (some (0,![(9,17),(13,23),(19,30),(0,11)])) ![(14,14),(11,25),(17,30),(0,13)] := endPiece (transfer piece396 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece398 : checked node285 4 (some (0,![(9,17),(13,23),(19,30),(0,11)])) ![(9,17),(14,14),(17,30),(0,13)] := by decide

private theorem piece399 : checked node668 5 none ![(12,14),(18,18),(24,27),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece397 (by decide) (by decide)
  · exact transfer piece398 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece400 : checked node249 5 none ![(15,17),(18,18),(24,27),(0,4)] := by decide

private theorem piece401 : checked node669 5 none ![(12,17),(18,18),(24,27),(0,4)] := splitPiece (transfer piece399 (by decide) (by decide)) (transfer piece400 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece402 : checked node0 3 none ![(11,17),(10,10),(13,21),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece403 : checked node214 3 none ![(11,17),(10,10),(22,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece404 : checked node342 3 none ![(11,17),(10,10),(22,26),(6,11)] := by decide

private theorem piece405 : checked node343 3 none ![(11,17),(10,10),(22,30),(6,11)] := splitPiece (transfer piece404 (by decide) (by decide)) (transfer piece348 (by decide) (by decide))

private theorem piece406 : checked node344 3 none ![(11,17),(10,10),(22,30),(0,11)] := splitPiece (transfer piece403 (by decide) (by decide)) (transfer piece405 (by decide) (by decide))

private theorem piece407 : checked node345 3 none ![(11,17),(10,10),(13,30),(0,11)] := splitPiece (transfer piece402 (by decide) (by decide)) (transfer piece406 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece408 : checked node1 3 none ![(11,17),(10,10),(13,30),(12,23)] := by decide

private theorem piece409 : checked node346 3 none ![(11,17),(10,10),(13,30),(0,23)] := splitPiece (transfer piece407 (by decide) (by decide)) (transfer piece408 (by decide) (by decide))

private theorem piece410 : checked node347 3 (some (0,![(11,17),(5,29),(15,30),(0,21)])) ![(11,17),(10,10),(13,30),(0,23)] := endPiece (transfer piece409 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece411 : checked node620 3 (some (0,![(11,17),(5,29),(15,30),(0,21)])) ![(11,17),(3,29),(13,30),(10,10)] := by decide

private theorem piece412 : checked node670 4 none ![(14,14),(11,25),(21,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece410 (by decide) (by decide)
  · trivial
  · exact transfer piece411 (by decide) (by decide)

private theorem piece413 : checked node671 4 (some (0,![(9,17),(13,23),(23,30),(0,11)])) ![(14,14),(11,25),(21,30),(0,13)] := endPiece (transfer piece412 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece414 : checked node285 4 (some (0,![(9,17),(13,23),(23,30),(0,11)])) ![(9,17),(14,14),(21,30),(0,13)] := by decide

private theorem piece415 : checked node672 5 none ![(12,14),(18,18),(28,30),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece413 (by decide) (by decide)
  · exact transfer piece414 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece416 : checked node249 5 none ![(15,17),(18,18),(28,30),(0,4)] := by decide

private theorem piece417 : checked node673 5 none ![(12,17),(18,18),(28,30),(0,4)] := splitPiece (transfer piece415 (by decide) (by decide)) (transfer piece416 (by decide) (by decide))

private theorem piece418 : checked node674 5 none ![(12,17),(18,18),(24,30),(0,4)] := splitPiece (transfer piece401 (by decide) (by decide)) (transfer piece417 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece419 : checked node675 5 none ![(12,17),(18,18),(24,27),(5,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece420 : checked node676 4 (some (0,![(9,17),(13,23),(23,30),(0,17)])) ![(14,14),(11,25),(21,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece421 : checked node626 4 (some (0,![(9,17),(13,23),(23,30),(0,17)])) ![(9,17),(14,14),(21,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece422 : checked node2 4 (some (0,![(9,17),(13,23),(23,30),(0,17)])) ![(9,17),(11,25),(21,30),(14,14)] := by decide

private theorem piece423 : checked node677 5 none ![(12,14),(18,18),(28,30),(5,9)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece420 (by decide) (by decide)
  · exact transfer piece421 (by decide) (by decide)
  · trivial
  · exact transfer piece422 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece424 : checked node249 5 none ![(15,17),(18,18),(28,30),(5,9)] := by decide

private theorem piece425 : checked node678 5 none ![(12,17),(18,18),(28,30),(5,9)] := splitPiece (transfer piece423 (by decide) (by decide)) (transfer piece424 (by decide) (by decide))

private theorem piece426 : checked node679 5 none ![(12,17),(18,18),(24,30),(5,9)] := splitPiece (transfer piece419 (by decide) (by decide)) (transfer piece425 (by decide) (by decide))

private theorem piece427 : checked node680 5 none ![(12,17),(18,18),(24,30),(0,9)] := splitPiece (transfer piece418 (by decide) (by decide)) (transfer piece426 (by decide) (by decide))

private theorem piece428 : checked node681 5 none ![(5,17),(18,18),(24,30),(0,9)] := splitPiece (transfer piece368 (by decide) (by decide)) (transfer piece427 (by decide) (by decide))

private theorem piece429 : checked node682 5 none ![(5,17),(18,18),(16,30),(0,9)] := splitPiece (transfer piece367 (by decide) (by decide)) (transfer piece428 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece430 : checked node683 5 none ![(18,29),(18,18),(16,30),(0,9)] := by decide

private theorem piece431 : checked node684 5 none ![(5,29),(18,18),(16,30),(0,9)] := splitPiece (transfer piece429 (by decide) (by decide)) (transfer piece430 (by decide) (by decide))

private theorem piece432 : checked node685 5 none ![(5,29),(18,18),(1,30),(0,9)] := splitPiece (transfer piece337 (by decide) (by decide)) (transfer piece431 (by decide) (by decide))

private theorem piece433 : checked node686 5 (some (0,![(5,29),(0,21),(1,30),(0,7)])) ![(5,29),(18,18),(1,30),(0,9)] := endPiece (transfer piece432 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece434 : checked node6 5 (some (0,![(5,29),(0,21),(1,30),(0,7)])) ![(5,29),(0,23),(18,18),(0,9)] := by decide

private theorem piece435 : checked node687 6 none ![(9,29),(1,15),(1,30),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece336 (by decide) (by decide)
  · exact transfer piece433 (by decide) (by decide)
  · exact transfer piece434 (by decide) (by decide)
  · trivial

private theorem piece436 : checked node688 6 (some (0,![(9,29),(3,13),(3,30),(0,30)])) ![(9,29),(1,15),(1,30),(0,0)] := endPiece (transfer piece435 (by decide) (by decide))

private theorem piece437 : checked node689 7 none ![(13,29),(8,8),(9,30),(0,25)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece436 (by decide) (by decide)

private theorem piece438 : checked node690 7 (some (0,![(13,29),(0,19),(11,30),(0,23)])) ![(13,29),(8,8),(9,30),(0,25)] := endPiece (transfer piece437 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece439 : checked node720 6 (some (0,![(9,29),(0,27),(3,30),(1,15)])) ![(18,18),(0,29),(1,30),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece440 : checked node0 6 none ![(9,29),(18,18),(1,15),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece441 : checked node725 6 none ![(9,19),(18,18),(16,23),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece442 : checked node3 4 none ![(11,17),(10,10),(9,19),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece443 : checked node214 4 none ![(11,17),(10,10),(20,30),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece444 : checked node435 4 none ![(11,17),(10,10),(20,25),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece445 : checked node443 4 none ![(11,17),(10,10),(26,30),(9,17)] := by decide

private theorem piece446 : checked node444 4 none ![(11,17),(10,10),(20,30),(9,17)] := splitPiece (transfer piece444 (by decide) (by decide)) (transfer piece445 (by decide) (by decide))

private theorem piece447 : checked node445 4 none ![(11,17),(10,10),(20,30),(0,17)] := splitPiece (transfer piece443 (by decide) (by decide)) (transfer piece446 (by decide) (by decide))

private theorem piece448 : checked node446 4 none ![(11,17),(10,10),(9,30),(0,17)] := splitPiece (transfer piece442 (by decide) (by decide)) (transfer piece447 (by decide) (by decide))

private theorem piece449 : checked node447 4 (some (0,![(11,17),(5,29),(11,30),(0,15)])) ![(11,17),(10,10),(9,30),(0,17)] := endPiece (transfer piece448 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece450 : checked node6 4 (some (0,![(11,17),(5,29),(11,30),(0,15)])) ![(11,17),(3,29),(10,10),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece451 : checked node650 4 (some (0,![(11,17),(5,29),(11,30),(0,15)])) ![(11,17),(3,29),(9,30),(10,10)] := by decide

private theorem piece452 : checked node726 5 none ![(14,14),(11,25),(17,30),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece449 (by decide) (by decide)
  · exact transfer piece450 (by decide) (by decide)
  · exact transfer piece451 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece453 : checked node729 5 none ![(14,14),(11,14),(17,23),(9,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece454 : checked node3 4 none ![(11,17),(10,10),(9,19),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece455 : checked node214 4 none ![(11,17),(10,10),(20,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece456 : checked node357 4 none ![(11,17),(10,10),(20,25),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece457 : checked node367 4 none ![(11,17),(10,10),(26,30),(6,11)] := by decide

private theorem piece458 : checked node368 4 none ![(11,17),(10,10),(20,30),(6,11)] := splitPiece (transfer piece456 (by decide) (by decide)) (transfer piece457 (by decide) (by decide))

private theorem piece459 : checked node369 4 none ![(11,17),(10,10),(20,30),(0,11)] := splitPiece (transfer piece455 (by decide) (by decide)) (transfer piece458 (by decide) (by decide))

private theorem piece460 : checked node370 4 none ![(11,17),(10,10),(9,30),(0,11)] := splitPiece (transfer piece454 (by decide) (by decide)) (transfer piece459 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece461 : checked node1 4 none ![(11,17),(10,10),(9,30),(12,23)] := by decide

private theorem piece462 : checked node371 4 none ![(11,17),(10,10),(9,30),(0,23)] := splitPiece (transfer piece460 (by decide) (by decide)) (transfer piece461 (by decide) (by decide))

private theorem piece463 : checked node372 4 (some (0,![(11,17),(9,23),(11,29),(1,21)])) ![(11,17),(10,10),(9,30),(0,23)] := endPiece (transfer piece462 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece464 : checked node730 4 (some (0,![(11,17),(9,23),(11,29),(1,21)])) ![(11,17),(7,25),(10,10),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece465 : checked node660 4 (some (0,![(11,17),(9,23),(11,29),(1,21)])) ![(11,17),(7,25),(9,30),(10,10)] := by decide

private theorem piece466 : checked node731 5 none ![(14,14),(15,18),(17,23),(9,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece463 (by decide) (by decide)
  · exact transfer piece464 (by decide) (by decide)
  · exact transfer piece465 (by decide) (by decide)

private theorem piece467 : checked node732 5 none ![(14,14),(11,18),(17,23),(9,13)] := splitPiece (transfer piece453 (by decide) (by decide)) (transfer piece466 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece468 : checked node1 5 none ![(14,14),(11,18),(17,23),(14,17)] := by decide

private theorem piece469 : checked node733 5 none ![(14,14),(11,18),(17,23),(9,17)] := splitPiece (transfer piece467 (by decide) (by decide)) (transfer piece468 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece470 : checked node734 5 none ![(14,14),(11,18),(24,30),(9,17)] := by decide

private theorem piece471 : checked node735 5 none ![(14,14),(11,18),(17,30),(9,17)] := splitPiece (transfer piece469 (by decide) (by decide)) (transfer piece470 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece472 : checked node463 5 none ![(14,14),(19,25),(17,30),(9,17)] := by decide

private theorem piece473 : checked node736 5 none ![(14,14),(11,25),(17,30),(9,17)] := splitPiece (transfer piece471 (by decide) (by decide)) (transfer piece472 (by decide) (by decide))

private theorem piece474 : checked node737 5 none ![(14,14),(11,25),(17,30),(0,17)] := splitPiece (transfer piece452 (by decide) (by decide)) (transfer piece473 (by decide) (by decide))

private theorem piece475 : checked node738 5 (some (0,![(5,17),(13,23),(19,30),(0,15)])) ![(14,14),(11,25),(17,30),(0,17)] := endPiece (transfer piece474 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece476 : checked node232 5 (some (0,![(5,17),(13,23),(19,30),(0,15)])) ![(5,17),(14,14),(17,30),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece477 : checked node2 5 (some (0,![(5,17),(13,23),(19,30),(0,15)])) ![(5,17),(11,25),(17,30),(14,14)] := by decide

private theorem piece478 : checked node739 6 none ![(9,14),(18,18),(24,30),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece475 (by decide) (by decide)
  · exact transfer piece476 (by decide) (by decide)
  · trivial
  · exact transfer piece477 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece479 : checked node249 6 none ![(15,19),(18,18),(24,30),(0,8)] := by decide

private theorem piece480 : checked node740 6 none ![(9,19),(18,18),(24,30),(0,8)] := splitPiece (transfer piece478 (by decide) (by decide)) (transfer piece479 (by decide) (by decide))

private theorem piece481 : checked node741 6 none ![(9,19),(18,18),(16,30),(0,8)] := splitPiece (transfer piece441 (by decide) (by decide)) (transfer piece480 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece482 : checked node0 5 none ![(14,14),(11,25),(9,19),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece483 : checked node0 4 none ![(11,17),(10,10),(13,21),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece484 : checked node214 4 none ![(11,17),(10,10),(22,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece485 : checked node342 4 none ![(11,17),(10,10),(22,26),(6,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece486 : checked node268 4 none ![(11,17),(10,10),(27,30),(6,11)] := by decide

private theorem piece487 : checked node343 4 none ![(11,17),(10,10),(22,30),(6,11)] := splitPiece (transfer piece485 (by decide) (by decide)) (transfer piece486 (by decide) (by decide))

private theorem piece488 : checked node344 4 none ![(11,17),(10,10),(22,30),(0,11)] := splitPiece (transfer piece484 (by decide) (by decide)) (transfer piece487 (by decide) (by decide))

private theorem piece489 : checked node345 4 none ![(11,17),(10,10),(13,30),(0,11)] := splitPiece (transfer piece483 (by decide) (by decide)) (transfer piece488 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece490 : checked node1 4 none ![(11,17),(10,10),(13,30),(12,23)] := by decide

private theorem piece491 : checked node346 4 none ![(11,17),(10,10),(13,30),(0,23)] := splitPiece (transfer piece489 (by decide) (by decide)) (transfer piece490 (by decide) (by decide))

private theorem piece492 : checked node347 4 (some (0,![(11,17),(5,29),(15,30),(0,21)])) ![(11,17),(10,10),(13,30),(0,23)] := endPiece (transfer piece491 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece493 : checked node620 4 (some (0,![(11,17),(5,29),(15,30),(0,21)])) ![(11,17),(3,29),(13,30),(10,10)] := by decide

private theorem piece494 : checked node670 5 none ![(14,14),(11,25),(20,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece492 (by decide) (by decide)
  · trivial
  · exact transfer piece493 (by decide) (by decide)

private theorem piece495 : checked node742 5 none ![(14,14),(11,25),(9,30),(0,13)] := splitPiece (transfer piece482 (by decide) (by decide)) (transfer piece494 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece496 : checked node1 5 none ![(14,14),(11,25),(9,30),(14,27)] := by decide

private theorem piece497 : checked node743 5 none ![(14,14),(11,25),(9,30),(0,27)] := splitPiece (transfer piece495 (by decide) (by decide)) (transfer piece496 (by decide) (by decide))

private theorem piece498 : checked node744 5 (some (0,![(5,17),(13,23),(11,29),(1,25)])) ![(14,14),(11,25),(9,30),(0,27)] := endPiece (transfer piece497 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece499 : checked node482 5 (some (0,![(5,17),(13,23),(11,29),(1,25)])) ![(5,17),(14,14),(9,30),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece500 : checked node462 5 (some (0,![(5,17),(13,23),(11,29),(1,25)])) ![(5,17),(11,25),(14,14),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece501 : checked node2 5 (some (0,![(5,17),(13,23),(11,29),(1,25)])) ![(5,17),(11,25),(9,30),(14,14)] := by decide

private theorem piece502 : checked node745 6 none ![(9,14),(18,18),(16,23),(9,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece498 (by decide) (by decide)
  · exact transfer piece499 (by decide) (by decide)
  · exact transfer piece500 (by decide) (by decide)
  · exact transfer piece501 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece503 : checked node463 6 none ![(15,19),(18,18),(16,23),(9,17)] := by decide

private theorem piece504 : checked node746 6 none ![(9,19),(18,18),(16,23),(9,17)] := splitPiece (transfer piece502 (by decide) (by decide)) (transfer piece503 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece505 : checked node655 5 none ![(14,14),(11,18),(17,23),(0,6)] := by decide

set_option maxHeartbeats 0 in
private theorem piece506 : checked node451 5 none ![(14,14),(11,14),(17,23),(7,13)] := by decide

private theorem piece507 : checked node372 4 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(10,10),(9,30),(0,23)] := endPiece (transfer piece462 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece508 : checked node656 4 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(7,25),(10,10),(0,23)] := by decide

set_option maxHeartbeats 0 in
private theorem piece509 : checked node660 4 (some (0,![(11,17),(9,23),(11,29),(0,21)])) ![(11,17),(7,25),(9,30),(10,10)] := by decide

private theorem piece510 : checked node661 5 none ![(14,14),(15,18),(17,23),(7,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece507 (by decide) (by decide)
  · exact transfer piece508 (by decide) (by decide)
  · exact transfer piece509 (by decide) (by decide)

private theorem piece511 : checked node662 5 none ![(14,14),(11,18),(17,23),(7,13)] := splitPiece (transfer piece506 (by decide) (by decide)) (transfer piece510 (by decide) (by decide))

private theorem piece512 : checked node663 5 none ![(14,14),(11,18),(17,23),(0,13)] := splitPiece (transfer piece505 (by decide) (by decide)) (transfer piece511 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece513 : checked node387 4 none ![(11,17),(10,10),(17,23),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece514 : checked node403 4 none ![(11,17),(10,10),(24,30),(0,11)] := by decide

private theorem piece515 : checked node404 4 none ![(11,17),(10,10),(17,30),(0,11)] := splitPiece (transfer piece513 (by decide) (by decide)) (transfer piece514 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece516 : checked node1 4 none ![(11,17),(10,10),(17,30),(12,23)] := by decide

private theorem piece517 : checked node405 4 none ![(11,17),(10,10),(17,30),(0,23)] := splitPiece (transfer piece515 (by decide) (by decide)) (transfer piece516 (by decide) (by decide))

private theorem piece518 : checked node406 4 (some (0,![(11,17),(5,23),(19,30),(0,21)])) ![(11,17),(10,10),(17,30),(0,23)] := endPiece (transfer piece517 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece519 : checked node349 4 (some (0,![(11,17),(5,23),(19,30),(0,21)])) ![(11,17),(3,25),(17,30),(10,10)] := by decide

private theorem piece520 : checked node664 5 none ![(14,14),(11,18),(24,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece518 (by decide) (by decide)
  · trivial
  · exact transfer piece519 (by decide) (by decide)

private theorem piece521 : checked node665 5 none ![(14,14),(11,18),(17,30),(0,13)] := splitPiece (transfer piece512 (by decide) (by decide)) (transfer piece520 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece522 : checked node412 5 none ![(14,14),(19,25),(17,30),(0,13)] := by decide

private theorem piece523 : checked node666 5 none ![(14,14),(11,25),(17,30),(0,13)] := splitPiece (transfer piece521 (by decide) (by decide)) (transfer piece522 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece524 : checked node1 5 none ![(14,14),(11,25),(17,30),(14,27)] := by decide

private theorem piece525 : checked node747 5 none ![(14,14),(11,25),(17,30),(0,27)] := splitPiece (transfer piece523 (by decide) (by decide)) (transfer piece524 (by decide) (by decide))

private theorem piece526 : checked node748 5 (some (0,![(5,17),(13,23),(19,30),(1,25)])) ![(14,14),(11,25),(17,30),(0,27)] := endPiece (transfer piece525 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece527 : checked node482 5 (some (0,![(5,17),(13,23),(19,30),(1,25)])) ![(5,17),(14,14),(17,30),(0,27)] := by decide

set_option maxHeartbeats 0 in
private theorem piece528 : checked node2 5 (some (0,![(5,17),(13,23),(19,30),(1,25)])) ![(5,17),(11,25),(17,30),(14,14)] := by decide

private theorem piece529 : checked node749 6 none ![(9,14),(18,18),(24,30),(9,17)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece526 (by decide) (by decide)
  · exact transfer piece527 (by decide) (by decide)
  · trivial
  · exact transfer piece528 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece530 : checked node249 6 none ![(15,19),(18,18),(24,30),(9,17)] := by decide

private theorem piece531 : checked node750 6 none ![(9,19),(18,18),(24,30),(9,17)] := splitPiece (transfer piece529 (by decide) (by decide)) (transfer piece530 (by decide) (by decide))

private theorem piece532 : checked node751 6 none ![(9,19),(18,18),(16,30),(9,17)] := splitPiece (transfer piece504 (by decide) (by decide)) (transfer piece531 (by decide) (by decide))

private theorem piece533 : checked node752 6 none ![(9,19),(18,18),(16,30),(0,17)] := splitPiece (transfer piece481 (by decide) (by decide)) (transfer piece532 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece534 : checked node463 6 none ![(20,29),(18,18),(16,30),(0,17)] := by decide

private theorem piece535 : checked node753 6 none ![(9,29),(18,18),(16,30),(0,17)] := splitPiece (transfer piece533 (by decide) (by decide)) (transfer piece534 (by decide) (by decide))

private theorem piece536 : checked node754 6 none ![(9,29),(18,18),(1,30),(0,17)] := splitPiece (transfer piece440 (by decide) (by decide)) (transfer piece535 (by decide) (by decide))

private theorem piece537 : checked node755 6 (some (0,![(9,29),(0,27),(3,30),(1,15)])) ![(9,29),(18,18),(1,30),(0,17)] := endPiece (transfer piece536 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece538 : checked node6 6 (some (0,![(9,29),(0,27),(3,30),(1,15)])) ![(9,29),(0,29),(18,18),(0,17)] := by decide

private theorem piece539 : checked node756 7 none ![(13,29),(0,21),(9,30),(8,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece439 (by decide) (by decide)
  · exact transfer piece537 (by decide) (by decide)
  · exact transfer piece538 (by decide) (by decide)
  · trivial

private theorem piece540 : checked node757 7 (some (0,![(13,29),(0,19),(11,30),(0,23)])) ![(13,29),(0,21),(9,30),(8,8)] := endPiece (transfer piece539 (by decide) (by decide))

private theorem piece541 : checked node758 8 none ![(16,29),(0,14),(16,30),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece438 (by decide) (by decide)
  · trivial
  · exact transfer piece540 (by decide) (by decide)

private theorem piece542 : checked node759 8 none ![(1,29),(0,14),(16,30),(0,15)] := splitPiece (transfer piece335 (by decide) (by decide)) (transfer piece541 (by decide) (by decide))

private theorem piece543 : checked node760 8 none ![(1,29),(0,14),(1,30),(0,15)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece542 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece544 : checked node605 6 (some (0,![(1,29),(1,29),(1,30),(0,7)])) ![(18,18),(0,29),(1,30),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece545 : checked node0 6 none ![(1,29),(18,18),(1,15),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece546 : checked node763 6 none ![(1,8),(18,18),(16,30),(0,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece547 : checked node3 6 none ![(9,15),(18,18),(16,19),(0,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece548 : checked node0 5 none ![(14,14),(11,25),(13,21),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece549 : checked node0 4 none ![(11,17),(10,10),(15,22),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece550 : checked node214 4 none ![(11,17),(10,10),(23,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece551 : checked node258 4 none ![(11,17),(10,10),(23,26),(6,11)] := by decide

private theorem piece552 : checked node269 4 none ![(11,17),(10,10),(23,30),(6,11)] := splitPiece (transfer piece551 (by decide) (by decide)) (transfer piece486 (by decide) (by decide))

private theorem piece553 : checked node270 4 none ![(11,17),(10,10),(23,30),(0,11)] := splitPiece (transfer piece550 (by decide) (by decide)) (transfer piece552 (by decide) (by decide))

private theorem piece554 : checked node271 4 none ![(11,17),(10,10),(15,30),(0,11)] := splitPiece (transfer piece549 (by decide) (by decide)) (transfer piece553 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece555 : checked node1 4 none ![(11,17),(10,10),(15,30),(12,23)] := by decide

private theorem piece556 : checked node272 4 none ![(11,17),(10,10),(15,30),(0,23)] := splitPiece (transfer piece554 (by decide) (by decide)) (transfer piece555 (by decide) (by decide))

private theorem piece557 : checked node273 4 (some (0,![(11,17),(5,29),(17,30),(0,21)])) ![(11,17),(10,10),(15,30),(0,23)] := endPiece (transfer piece556 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece558 : checked node630 4 (some (0,![(11,17),(5,29),(17,30),(0,21)])) ![(11,17),(3,29),(15,30),(10,10)] := by decide

private theorem piece559 : checked node631 5 none ![(14,14),(11,25),(22,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece557 (by decide) (by decide)
  · trivial
  · exact transfer piece558 (by decide) (by decide)

private theorem piece560 : checked node632 5 none ![(14,14),(11,25),(13,30),(0,13)] := splitPiece (transfer piece548 (by decide) (by decide)) (transfer piece559 (by decide) (by decide))

private theorem piece561 : checked node633 5 (some (0,![(5,15),(13,23),(15,29),(0,11)])) ![(14,14),(11,25),(13,30),(0,13)] := endPiece (transfer piece560 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece562 : checked node767 5 (some (0,![(5,15),(13,23),(15,29),(0,11)])) ![(5,15),(14,14),(13,30),(0,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece563 : checked node6 5 (some (0,![(5,15),(13,23),(15,29),(0,11)])) ![(5,15),(11,25),(14,14),(0,13)] := by decide

private theorem piece564 : checked node768 6 none ![(9,12),(18,18),(20,23),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece561 (by decide) (by decide)
  · exact transfer piece562 (by decide) (by decide)
  · exact transfer piece563 (by decide) (by decide)
  · trivial

set_option maxHeartbeats 0 in
private theorem piece565 : checked node778 6 none ![(13,15),(18,18),(20,23),(0,2)] := by decide

set_option maxHeartbeats 0 in
private theorem piece566 : checked node0 6 none ![(13,15),(18,18),(20,21),(3,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece567 : checked node0 5 none ![(14,14),(11,25),(15,22),(0,13)] := by decide

private theorem piece568 : checked node631 5 none ![(14,14),(11,25),(23,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece557 (by decide) (by decide)
  · trivial
  · exact transfer piece558 (by decide) (by decide)

private theorem piece569 : checked node779 5 none ![(14,14),(11,25),(15,30),(0,13)] := splitPiece (transfer piece567 (by decide) (by decide)) (transfer piece568 (by decide) (by decide))

private theorem piece570 : checked node780 5 (some (0,![(9,17),(13,23),(17,29),(0,11)])) ![(14,14),(11,25),(15,30),(0,13)] := endPiece (transfer piece569 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece571 : checked node285 5 (some (0,![(9,17),(13,23),(17,29),(0,11)])) ![(9,17),(14,14),(15,30),(0,13)] := by decide

private theorem piece572 : checked node781 6 none ![(13,14),(18,18),(22,23),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece570 (by decide) (by decide)
  · exact transfer piece571 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece573 : checked node249 6 none ![(15,15),(18,18),(22,23),(3,4)] := by decide

private theorem piece574 : checked node782 6 none ![(13,15),(18,18),(22,23),(3,4)] := splitPiece (transfer piece572 (by decide) (by decide)) (transfer piece573 (by decide) (by decide))

private theorem piece575 : checked node783 6 none ![(13,15),(18,18),(20,23),(3,4)] := splitPiece (transfer piece566 (by decide) (by decide)) (transfer piece574 (by decide) (by decide))

private theorem piece576 : checked node784 6 none ![(13,15),(18,18),(20,23),(0,4)] := splitPiece (transfer piece565 (by decide) (by decide)) (transfer piece575 (by decide) (by decide))

private theorem piece577 : checked node785 6 none ![(9,15),(18,18),(20,23),(0,4)] := splitPiece (transfer piece564 (by decide) (by decide)) (transfer piece576 (by decide) (by decide))

private theorem piece578 : checked node786 6 none ![(9,15),(18,18),(16,23),(0,4)] := splitPiece (transfer piece547 (by decide) (by decide)) (transfer piece577 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece579 : checked node3 6 none ![(9,15),(18,18),(16,19),(5,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece580 : checked node643 6 none ![(9,12),(18,18),(20,23),(5,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece581 : checked node0 6 none ![(13,15),(18,18),(20,21),(5,7)] := by decide

set_option maxHeartbeats 0 in
private theorem piece582 : checked node3 4 none ![(11,17),(10,10),(7,18),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece583 : checked node214 4 none ![(11,17),(10,10),(19,30),(0,8)] := by decide

set_option maxHeartbeats 0 in
private theorem piece584 : checked node792 4 none ![(11,17),(10,10),(19,24),(9,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece585 : checked node804 4 none ![(11,17),(10,10),(25,30),(9,17)] := by decide

private theorem piece586 : checked node805 4 none ![(11,17),(10,10),(19,30),(9,17)] := splitPiece (transfer piece584 (by decide) (by decide)) (transfer piece585 (by decide) (by decide))

private theorem piece587 : checked node806 4 none ![(11,17),(10,10),(19,30),(0,17)] := splitPiece (transfer piece583 (by decide) (by decide)) (transfer piece586 (by decide) (by decide))

private theorem piece588 : checked node807 4 none ![(11,17),(10,10),(7,30),(0,17)] := splitPiece (transfer piece582 (by decide) (by decide)) (transfer piece587 (by decide) (by decide))

private theorem piece589 : checked node808 4 (some (0,![(11,17),(5,29),(9,30),(0,15)])) ![(11,17),(10,10),(7,30),(0,17)] := endPiece (transfer piece588 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece590 : checked node6 4 (some (0,![(11,17),(5,29),(9,30),(0,15)])) ![(11,17),(3,29),(10,10),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece591 : checked node773 4 (some (0,![(11,17),(5,29),(9,30),(0,15)])) ![(11,17),(3,29),(7,30),(10,10)] := by decide

private theorem piece592 : checked node809 5 none ![(14,14),(11,25),(15,30),(0,8)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece589 (by decide) (by decide)
  · exact transfer piece590 (by decide) (by decide)
  · exact transfer piece591 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece593 : checked node811 5 none ![(14,14),(11,25),(15,30),(9,17)] := by decide

private theorem piece594 : checked node812 5 none ![(14,14),(11,25),(15,30),(0,17)] := splitPiece (transfer piece592 (by decide) (by decide)) (transfer piece593 (by decide) (by decide))

private theorem piece595 : checked node813 5 (some (0,![(9,17),(13,23),(17,29),(0,15)])) ![(14,14),(11,25),(15,30),(0,17)] := endPiece (transfer piece594 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece596 : checked node232 5 (some (0,![(9,17),(13,23),(17,29),(0,15)])) ![(9,17),(14,14),(15,30),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece597 : checked node2 5 (some (0,![(9,17),(13,23),(17,29),(0,15)])) ![(9,17),(11,25),(15,30),(14,14)] := by decide

private theorem piece598 : checked node814 6 none ![(13,14),(18,18),(22,23),(5,7)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece595 (by decide) (by decide)
  · exact transfer piece596 (by decide) (by decide)
  · trivial
  · exact transfer piece597 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece599 : checked node249 6 none ![(15,15),(18,18),(22,23),(5,7)] := by decide

private theorem piece600 : checked node815 6 none ![(13,15),(18,18),(22,23),(5,7)] := splitPiece (transfer piece598 (by decide) (by decide)) (transfer piece599 (by decide) (by decide))

private theorem piece601 : checked node816 6 none ![(13,15),(18,18),(20,23),(5,7)] := splitPiece (transfer piece581 (by decide) (by decide)) (transfer piece600 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece602 : checked node824 6 none ![(13,15),(18,18),(20,23),(8,9)] := by decide

private theorem piece603 : checked node825 6 none ![(13,15),(18,18),(20,23),(5,9)] := splitPiece (transfer piece601 (by decide) (by decide)) (transfer piece602 (by decide) (by decide))

private theorem piece604 : checked node826 6 none ![(9,15),(18,18),(20,23),(5,9)] := splitPiece (transfer piece580 (by decide) (by decide)) (transfer piece603 (by decide) (by decide))

private theorem piece605 : checked node827 6 none ![(9,15),(18,18),(16,23),(5,9)] := splitPiece (transfer piece579 (by decide) (by decide)) (transfer piece604 (by decide) (by decide))

private theorem piece606 : checked node828 6 none ![(9,15),(18,18),(16,23),(0,9)] := splitPiece (transfer piece578 (by decide) (by decide)) (transfer piece605 (by decide) (by decide))

private theorem piece607 : checked node667 5 (some (0,![(5,15),(13,23),(19,30),(0,11)])) ![(14,14),(11,25),(17,30),(0,13)] := endPiece (transfer piece523 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece608 : checked node767 5 (some (0,![(5,15),(13,23),(19,30),(0,11)])) ![(5,15),(14,14),(17,30),(0,13)] := by decide

private theorem piece609 : checked node829 6 none ![(9,12),(18,18),(24,30),(0,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece607 (by decide) (by decide)
  · exact transfer piece608 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece610 : checked node841 6 none ![(13,15),(18,18),(24,27),(0,2)] := by decide

private theorem piece611 : checked node667 5 (some (0,![(9,17),(13,23),(19,30),(0,11)])) ![(14,14),(11,25),(17,30),(0,13)] := endPiece (transfer piece523 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece612 : checked node285 5 (some (0,![(9,17),(13,23),(19,30),(0,11)])) ![(9,17),(14,14),(17,30),(0,13)] := by decide

private theorem piece613 : checked node668 6 none ![(13,14),(18,18),(24,25),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece611 (by decide) (by decide)
  · exact transfer piece612 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece614 : checked node249 6 none ![(15,15),(18,18),(24,25),(3,4)] := by decide

private theorem piece615 : checked node669 6 none ![(13,15),(18,18),(24,25),(3,4)] := splitPiece (transfer piece613 (by decide) (by decide)) (transfer piece614 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece616 : checked node3 4 none ![(11,17),(10,10),(11,20),(0,11)] := by decide

set_option maxHeartbeats 0 in
private theorem piece617 : checked node214 4 none ![(11,17),(10,10),(21,30),(0,5)] := by decide

set_option maxHeartbeats 0 in
private theorem piece618 : checked node846 4 none ![(11,17),(10,10),(21,25),(6,11)] := by decide

private theorem piece619 : checked node847 4 none ![(11,17),(10,10),(21,30),(6,11)] := splitPiece (transfer piece618 (by decide) (by decide)) (transfer piece457 (by decide) (by decide))

private theorem piece620 : checked node848 4 none ![(11,17),(10,10),(21,30),(0,11)] := splitPiece (transfer piece617 (by decide) (by decide)) (transfer piece619 (by decide) (by decide))

private theorem piece621 : checked node849 4 none ![(11,17),(10,10),(11,30),(0,11)] := splitPiece (transfer piece616 (by decide) (by decide)) (transfer piece620 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece622 : checked node1 4 none ![(11,17),(10,10),(11,30),(12,23)] := by decide

private theorem piece623 : checked node850 4 none ![(11,17),(10,10),(11,30),(0,23)] := splitPiece (transfer piece621 (by decide) (by decide)) (transfer piece622 (by decide) (by decide))

private theorem piece624 : checked node851 4 (some (0,![(11,17),(5,29),(13,30),(0,21)])) ![(11,17),(10,10),(11,30),(0,23)] := endPiece (transfer piece623 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece625 : checked node836 4 (some (0,![(11,17),(5,29),(13,30),(0,21)])) ![(11,17),(3,29),(11,30),(10,10)] := by decide

private theorem piece626 : checked node852 5 none ![(14,14),(11,25),(19,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece624 (by decide) (by decide)
  · trivial
  · exact transfer piece625 (by decide) (by decide)

private theorem piece627 : checked node853 5 (some (0,![(9,17),(13,23),(21,30),(0,11)])) ![(14,14),(11,25),(19,30),(0,13)] := endPiece (transfer piece626 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece628 : checked node285 5 (some (0,![(9,17),(13,23),(21,30),(0,11)])) ![(9,17),(14,14),(19,30),(0,13)] := by decide

private theorem piece629 : checked node854 6 none ![(13,14),(18,18),(26,27),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece627 (by decide) (by decide)
  · exact transfer piece628 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece630 : checked node249 6 none ![(15,15),(18,18),(26,27),(3,4)] := by decide

private theorem piece631 : checked node855 6 none ![(13,15),(18,18),(26,27),(3,4)] := splitPiece (transfer piece629 (by decide) (by decide)) (transfer piece630 (by decide) (by decide))

private theorem piece632 : checked node856 6 none ![(13,15),(18,18),(24,27),(3,4)] := splitPiece (transfer piece615 (by decide) (by decide)) (transfer piece631 (by decide) (by decide))

private theorem piece633 : checked node857 6 none ![(13,15),(18,18),(24,27),(0,4)] := splitPiece (transfer piece610 (by decide) (by decide)) (transfer piece632 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece634 : checked node861 6 none ![(13,15),(18,18),(28,30),(0,2)] := by decide

private theorem piece635 : checked node670 5 none ![(14,14),(11,25),(21,30),(0,13)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece492 (by decide) (by decide)
  · trivial
  · exact transfer piece493 (by decide) (by decide)

private theorem piece636 : checked node671 5 (some (0,![(9,17),(13,23),(23,30),(0,11)])) ![(14,14),(11,25),(21,30),(0,13)] := endPiece (transfer piece635 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece637 : checked node285 5 (some (0,![(9,17),(13,23),(23,30),(0,11)])) ![(9,17),(14,14),(21,30),(0,13)] := by decide

private theorem piece638 : checked node672 6 none ![(13,14),(18,18),(28,30),(3,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece636 (by decide) (by decide)
  · exact transfer piece637 (by decide) (by decide)
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece639 : checked node249 6 none ![(15,15),(18,18),(28,30),(3,4)] := by decide

private theorem piece640 : checked node673 6 none ![(13,15),(18,18),(28,30),(3,4)] := splitPiece (transfer piece638 (by decide) (by decide)) (transfer piece639 (by decide) (by decide))

private theorem piece641 : checked node862 6 none ![(13,15),(18,18),(28,30),(0,4)] := splitPiece (transfer piece634 (by decide) (by decide)) (transfer piece640 (by decide) (by decide))

private theorem piece642 : checked node863 6 none ![(13,15),(18,18),(24,30),(0,4)] := splitPiece (transfer piece633 (by decide) (by decide)) (transfer piece641 (by decide) (by decide))

private theorem piece643 : checked node864 6 none ![(9,15),(18,18),(24,30),(0,4)] := splitPiece (transfer piece609 (by decide) (by decide)) (transfer piece642 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece644 : checked node654 6 none ![(9,12),(18,18),(24,30),(5,9)] := by decide

private theorem piece645 : checked node738 5 (some (0,![(9,17),(13,23),(19,30),(0,15)])) ![(14,14),(11,25),(17,30),(0,17)] := endPiece (transfer piece474 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece646 : checked node232 5 (some (0,![(9,17),(13,23),(19,30),(0,15)])) ![(9,17),(14,14),(17,30),(0,17)] := by decide

set_option maxHeartbeats 0 in
private theorem piece647 : checked node2 5 (some (0,![(9,17),(13,23),(19,30),(0,15)])) ![(9,17),(11,25),(17,30),(14,14)] := by decide

private theorem piece648 : checked node739 6 none ![(13,14),(18,18),(24,25),(5,7)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece645 (by decide) (by decide)
  · exact transfer piece646 (by decide) (by decide)
  · trivial
  · exact transfer piece647 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece649 : checked node249 6 none ![(15,15),(18,18),(24,25),(5,7)] := by decide

private theorem piece650 : checked node740 6 none ![(13,15),(18,18),(24,25),(5,7)] := splitPiece (transfer piece648 (by decide) (by decide)) (transfer piece649 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece651 : checked node873 6 none ![(13,15),(18,18),(26,27),(5,7)] := by decide

private theorem piece652 : checked node874 6 none ![(13,15),(18,18),(24,27),(5,7)] := splitPiece (transfer piece650 (by decide) (by decide)) (transfer piece651 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece653 : checked node675 6 none ![(13,15),(18,18),(24,25),(8,9)] := by decide

set_option maxHeartbeats 0 in
private theorem piece654 : checked node888 5 (some (0,![(9,17),(13,23),(21,30),(1,17)])) ![(14,14),(11,25),(19,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece655 : checked node626 5 (some (0,![(9,17),(13,23),(21,30),(1,17)])) ![(9,17),(14,14),(19,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece656 : checked node2 5 (some (0,![(9,17),(13,23),(21,30),(1,17)])) ![(9,17),(11,25),(19,30),(14,14)] := by decide

private theorem piece657 : checked node889 6 none ![(13,14),(18,18),(26,27),(8,9)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece654 (by decide) (by decide)
  · exact transfer piece655 (by decide) (by decide)
  · trivial
  · exact transfer piece656 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece658 : checked node249 6 none ![(15,15),(18,18),(26,27),(8,9)] := by decide

private theorem piece659 : checked node890 6 none ![(13,15),(18,18),(26,27),(8,9)] := splitPiece (transfer piece657 (by decide) (by decide)) (transfer piece658 (by decide) (by decide))

private theorem piece660 : checked node891 6 none ![(13,15),(18,18),(24,27),(8,9)] := splitPiece (transfer piece653 (by decide) (by decide)) (transfer piece659 (by decide) (by decide))

private theorem piece661 : checked node892 6 none ![(13,15),(18,18),(24,27),(5,9)] := splitPiece (transfer piece652 (by decide) (by decide)) (transfer piece660 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece662 : checked node895 6 none ![(13,15),(18,18),(28,30),(5,7)] := by decide

set_option maxHeartbeats 0 in
private theorem piece663 : checked node676 5 (some (0,![(9,17),(13,23),(23,30),(1,17)])) ![(14,14),(11,25),(21,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece664 : checked node626 5 (some (0,![(9,17),(13,23),(23,30),(1,17)])) ![(9,17),(14,14),(21,30),(0,19)] := by decide

set_option maxHeartbeats 0 in
private theorem piece665 : checked node2 5 (some (0,![(9,17),(13,23),(23,30),(1,17)])) ![(9,17),(11,25),(21,30),(14,14)] := by decide

private theorem piece666 : checked node677 6 none ![(13,14),(18,18),(28,30),(8,9)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece663 (by decide) (by decide)
  · exact transfer piece664 (by decide) (by decide)
  · trivial
  · exact transfer piece665 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece667 : checked node249 6 none ![(15,15),(18,18),(28,30),(8,9)] := by decide

private theorem piece668 : checked node678 6 none ![(13,15),(18,18),(28,30),(8,9)] := splitPiece (transfer piece666 (by decide) (by decide)) (transfer piece667 (by decide) (by decide))

private theorem piece669 : checked node896 6 none ![(13,15),(18,18),(28,30),(5,9)] := splitPiece (transfer piece662 (by decide) (by decide)) (transfer piece668 (by decide) (by decide))

private theorem piece670 : checked node897 6 none ![(13,15),(18,18),(24,30),(5,9)] := splitPiece (transfer piece661 (by decide) (by decide)) (transfer piece669 (by decide) (by decide))

private theorem piece671 : checked node898 6 none ![(9,15),(18,18),(24,30),(5,9)] := splitPiece (transfer piece644 (by decide) (by decide)) (transfer piece670 (by decide) (by decide))

private theorem piece672 : checked node899 6 none ![(9,15),(18,18),(24,30),(0,9)] := splitPiece (transfer piece643 (by decide) (by decide)) (transfer piece671 (by decide) (by decide))

private theorem piece673 : checked node900 6 none ![(9,15),(18,18),(16,30),(0,9)] := splitPiece (transfer piece606 (by decide) (by decide)) (transfer piece672 (by decide) (by decide))

private theorem piece674 : checked node901 6 none ![(1,15),(18,18),(16,30),(0,9)] := splitPiece (transfer piece546 (by decide) (by decide)) (transfer piece673 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece675 : checked node683 6 none ![(16,29),(18,18),(16,30),(0,9)] := by decide

private theorem piece676 : checked node902 6 none ![(1,29),(18,18),(16,30),(0,9)] := splitPiece (transfer piece674 (by decide) (by decide)) (transfer piece675 (by decide) (by decide))

private theorem piece677 : checked node903 6 none ![(1,29),(18,18),(1,30),(0,9)] := splitPiece (transfer piece545 (by decide) (by decide)) (transfer piece676 (by decide) (by decide))

private theorem piece678 : checked node904 6 (some (0,![(1,29),(1,29),(1,30),(0,7)])) ![(1,29),(18,18),(1,30),(0,9)] := endPiece (transfer piece677 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece679 : checked node6 6 (some (0,![(1,29),(1,29),(1,30),(0,7)])) ![(1,29),(0,29),(18,18),(0,9)] := by decide

private theorem piece680 : checked node905 7 none ![(1,29),(7,29),(1,30),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece544 (by decide) (by decide)
  · exact transfer piece678 (by decide) (by decide)
  · exact transfer piece679 (by decide) (by decide)
  · trivial

private theorem piece681 : checked node906 7 (some (0,![(1,29),(9,29),(1,30),(0,23)])) ![(1,29),(7,29),(1,30),(0,0)] := endPiece (transfer piece680 (by decide) (by decide))

private theorem piece682 : checked node907 8 none ![(1,29),(15,29),(1,30),(0,15)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece681 (by decide) (by decide)

private theorem piece683 : checked node908 8 none ![(1,29),(0,29),(1,30),(0,15)] := splitPiece (transfer piece543 (by decide) (by decide)) (transfer piece682 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece684 : checked node924 8 none ![(1,29),(0,14),(1,15),(16,30)] := by decide

private theorem piece685 : checked node204 7 none ![(1,19),(0,21),(22,22),(7,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece89 (by decide) (by decide)

private theorem piece686 : checked node205 7 (some (0,![(1,19),(0,19),(11,30),(9,30)])) ![(1,19),(0,21),(22,22),(7,30)] := endPiece (transfer piece685 (by decide) (by decide))

private theorem piece687 : checked node598 7 (some (0,![(1,19),(0,19),(11,30),(9,30)])) ![(1,19),(0,21),(9,30),(22,22)] := endPiece (transfer piece333 (by decide) (by decide))

private theorem piece688 : checked node599 8 none ![(1,15),(0,14),(16,30),(16,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece686 (by decide) (by decide)
  · exact transfer piece687 (by decide) (by decide)

private theorem piece689 : checked node689 7 none ![(13,29),(8,8),(9,30),(7,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece436 (by decide) (by decide)

private theorem piece690 : checked node690 7 (some (0,![(13,29),(0,19),(11,30),(9,30)])) ![(13,29),(8,8),(9,30),(7,30)] := endPiece (transfer piece689 (by decide) (by decide))

private theorem piece691 : checked node757 7 (some (0,![(13,29),(0,19),(11,30),(9,30)])) ![(13,29),(0,21),(9,30),(8,8)] := endPiece (transfer piece539 (by decide) (by decide))

private theorem piece692 : checked node758 8 none ![(16,29),(0,14),(16,30),(16,30)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece690 (by decide) (by decide)
  · trivial
  · exact transfer piece691 (by decide) (by decide)

private theorem piece693 : checked node759 8 none ![(1,29),(0,14),(16,30),(16,30)] := splitPiece (transfer piece688 (by decide) (by decide)) (transfer piece692 (by decide) (by decide))

private theorem piece694 : checked node925 8 none ![(1,29),(0,14),(1,30),(16,30)] := splitPiece (transfer piece684 (by decide) (by decide)) (transfer piece693 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece695 : checked node1 8 none ![(1,29),(15,29),(1,30),(16,30)] := by decide

private theorem piece696 : checked node926 8 none ![(1,29),(0,29),(1,30),(16,30)] := splitPiece (transfer piece694 (by decide) (by decide)) (transfer piece695 (by decide) (by decide))

private theorem piece697 : checked node927 8 none ![(1,29),(0,29),(1,30),(0,30)] := splitPiece (transfer piece683 (by decide) (by decide)) (transfer piece696 (by decide) (by decide))

private theorem dead : checked node927 8 none (cap) := transfer piece697 rfl (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![6,12,12,15] : Fin 4 → ℝ) i) : 2*L ≤ 45*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<15) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) cap (by decide) node927 8 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1,cost2] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(15/4:ℝ)*a ∨ U<(15/8:ℝ)*c ∨ U<(3/2:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/45) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric15

end Patrolling
