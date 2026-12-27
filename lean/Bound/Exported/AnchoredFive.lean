import Bound.AnchoredMetric

namespace Patrolling

namespace AnchoredFive

def pos (i : Fin 2) (j : Fin 18) : ℕ :=
  (#[#[0,24,36,40,48,60,60,72,84,84,96,108,108,120,128,132,144,168],
    #[0,24,36,42,48,60,63,72,84,87,99,108,111,123,129,135,147,171]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[36,36,36,60],
    #[36,36,36,63]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,0,0,1,1,1,1,1,1,3,3,3,3,5,5,9,9,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,31],
    #[0,0,0,0,1,1,1,1,1,1,3,3,3,3,5,5,9,9,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,31],
    #[0,0,0,0,1,1,1,1,1,1,3,3,3,3,5,5,9,9,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,31],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,23]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[3,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,25,25,29,29,31,31,31,31,33,33,33,33,33,33,34,34,34,34],
    #[3,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,25,25,29,29,31,31,31,31,33,33,33,33,33,33,34,34,34,34],
    #[3,9,9,13,13,15,15,15,15,19,19,19,19,21,21,25,25,25,25,29,29,31,31,31,31,33,33,33,33,33,33,34,34,34,34],
    #[11,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,33,33,33,33,34,34,34,34,34,34,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[12,12,12,20],
    #[12,12,12,21]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,19,19,19,19,21,21,25,25,25,25,27,27,31,31,33],
    #[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,19,19,19,19,21,21,25,25,25,25,27,27,31,31,33],
    #[0,0,1,1,3,3,3,3,5,5,9,9,9,9,11,11,15,15,15,15,19,19,19,19,21,21,25,25,25,25,27,27,31,31,33],
    #[0,0,1,1,1,1,1,1,3,3,5,5,7,7,9,9,13,13,13,13,15,15,19,19,19,19,21,21,23,23,25,25,27,27,33]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,19,19,23,23,25,25,25,25,29,29,31,31,31,31,33,33,34,34],
    #[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,19,19,23,23,25,25,25,25,29,29,31,31,31,31,33,33,34,34],
    #[1,3,3,7,7,9,9,9,9,13,13,15,15,15,15,19,19,19,19,23,23,25,25,25,25,29,29,31,31,31,31,33,33,34,34],
    #[1,7,7,9,9,11,11,13,13,15,15,15,15,19,19,21,21,21,21,25,25,27,27,29,29,31,31,33,33,33,33,33,33,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost2 (i : Fin 2) (j : Fin 4) : ℕ :=
  (#[#[24,24,24,40],
    #[24,24,24,42]][i.val]! : Array ℕ)[j.val]!

private def lo2 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[0,0,1,1,1,1,1,1,3,3,5,5,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,21,21,25,25,27,27,33],
    #[0,0,1,1,1,1,1,1,3,3,5,5,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,21,21,25,25,27,27,33],
    #[0,0,1,1,1,1,1,1,3,3,5,5,5,5,9,9,11,11,13,13,15,15,17,17,19,19,21,21,21,21,25,25,27,27,33],
    #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,3,3,7,7,7,7,9,9,13,13,13,13,15,15,19,19,19,19,21,21,29]][i.val]! : Array ℕ)[j.val]!

private def hi2 (i : Fin 4) (j : Fin 35) : ℕ :=
  (#[#[1,7,7,9,9,13,13,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,29,29,31,31,33,33,33,33,33,33,34,34],
    #[1,7,7,9,9,13,13,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,29,29,31,31,33,33,33,33,33,33,34,34],
    #[1,7,7,9,9,13,13,13,13,15,15,17,17,19,19,21,21,23,23,25,25,29,29,29,29,31,31,33,33,33,33,33,33,34,34],
    #[5,13,13,15,15,15,15,19,19,21,21,21,21,25,25,27,27,27,27,31,31,33,33,33,33,33,33,33,33,34,34,34,34,34,34]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 2 → Fin 4 → ℕ := ![![cost0,cost1,cost2]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![lo0,lo1,lo2]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 17 → ℕ := ![![hi0,hi1,hi2]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/3]

private def node0 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 16 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 15 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node0

private def node7 : MidTree 4 := .ask 15 ![.empty, .empty, node6, .empty]

private def node8 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, node4]

private def node9 : MidTree 4 := .split 1 19 node7 node8

private def node10 : MidTree 4 := .split 3 2 node9 node9

private def node11 : MidTree 4 := .split 2 30 node0 node10

private def node12 : MidTree 4 := .split 1 21 node11 node8

private def node13 : MidTree 4 := .split 3 11 node0 node1

private def node14 : MidTree 4 := .endState node13

private def node15 : MidTree 4 := .ask 15 ![.empty, .empty, node14, .empty]

private def node16 : MidTree 4 := .split 1 19 node15 node8

private def node17 : MidTree 4 := .split 2 30 node0 node16

private def node18 : MidTree 4 := .split 1 21 node17 node8

private def node19 : MidTree 4 := .split 3 4 node12 node18

private def node20 : MidTree 4 := .split 1 25 node19 node8

private def node21 : MidTree 4 := .split 2 26 node0 node20

private def node22 : MidTree 4 := .split 3 13 node0 node1

private def node23 : MidTree 4 := .endState node22

private def node24 : MidTree 4 := .ask 15 ![.empty, .empty, node23, .empty]

private def node25 : MidTree 4 := .split 1 19 node24 node8

private def node26 : MidTree 4 := .split 3 11 node25 node1

private def node27 : MidTree 4 := .split 2 30 node0 node26

private def node28 : MidTree 4 := .split 1 21 node27 node8

private def node29 : MidTree 4 := .split 3 13 node28 node1

private def node30 : MidTree 4 := .split 1 25 node29 node8

private def node31 : MidTree 4 := .split 2 26 node0 node30

private def node32 : MidTree 4 := .split 3 8 node21 node31

private def node33 : MidTree 4 := .split 1 17 node5 node32

private def node34 : MidTree 4 := .split 2 17 node0 node33

private def node35 : MidTree 4 := .split 3 17 node34 node1

private def node36 : MidTree 4 := .endState node35

private def node37 : MidTree 4 := .midState node1

private def node38 : MidTree 4 := .split 3 22 node6 node37

private def node39 : MidTree 4 := .split 1 14 node38 node38

private def node40 : MidTree 4 := .split 0 2 node39 node39

private def node41 : MidTree 4 := .split 0 2 node38 node38

private def node42 : MidTree 4 := .split 1 15 node40 node41

private def node43 : MidTree 4 := .split 3 20 node6 node42

private def node44 : MidTree 4 := .split 0 4 node43 node4

private def node45 : MidTree 4 := .split 1 19 node38 node38

private def node46 : MidTree 4 := .split 0 2 node45 node45

private def node47 : MidTree 4 := .split 3 20 node6 node46

private def node48 : MidTree 4 := .split 0 4 node47 node4

private def node49 : MidTree 4 := .split 1 17 node44 node48

private def node50 : MidTree 4 := .split 3 17 node6 node49

private def node51 : MidTree 4 := .split 0 7 node50 node4

private def node52 : MidTree 4 := .split 1 23 node38 node38

private def node53 : MidTree 4 := .split 0 2 node52 node52

private def node54 : MidTree 4 := .split 3 20 node6 node53

private def node55 : MidTree 4 := .split 0 4 node54 node4

private def node56 : MidTree 4 := .split 1 27 node38 node38

private def node57 : MidTree 4 := .split 0 2 node56 node56

private def node58 : MidTree 4 := .split 3 20 node6 node57

private def node59 : MidTree 4 := .split 0 4 node58 node4

private def node60 : MidTree 4 := .split 1 25 node55 node59

private def node61 : MidTree 4 := .split 3 17 node6 node60

private def node62 : MidTree 4 := .split 0 7 node61 node4

private def node63 : MidTree 4 := .split 1 21 node51 node62

private def node64 : MidTree 4 := .split 3 11 node6 node63

private def node65 : MidTree 4 := .split 0 13 node64 node14

private def node66 : MidTree 4 := .ask 15 ![.empty, .empty, node65, .empty]

private def node67 : MidTree 4 := .split 0 19 node7 node8

private def node68 : MidTree 4 := .split 3 2 node67 node67

private def node69 : MidTree 4 := .split 2 30 node0 node68

private def node70 : MidTree 4 := .split 0 21 node69 node8

private def node71 : MidTree 4 := .split 0 19 node15 node8

private def node72 : MidTree 4 := .split 2 30 node0 node71

private def node73 : MidTree 4 := .split 0 21 node72 node8

private def node74 : MidTree 4 := .split 3 4 node70 node73

private def node75 : MidTree 4 := .split 2 26 node0 node74

private def node76 : MidTree 4 := .split 0 17 node66 node75

private def node77 : MidTree 4 := .split 3 21 node6 node37

private def node78 : MidTree 4 := .split 1 17 node77 node77

private def node79 : MidTree 4 := .split 0 7 node78 node4

private def node80 : MidTree 4 := .split 3 25 node79 node37

private def node81 : MidTree 4 := .split 0 7 node77 node4

private def node82 : MidTree 4 := .split 3 25 node81 node37

private def node83 : MidTree 4 := .split 1 21 node80 node82

private def node84 : MidTree 4 := .split 0 13 node83 node4

private def node85 : MidTree 4 := .split 3 16 node6 node84

private def node86 : MidTree 4 := .ask 15 ![.empty, .empty, node85, node37]

private def node87 : MidTree 4 := .split 0 19 node24 node8

private def node88 : MidTree 4 := .split 3 11 node87 node1

private def node89 : MidTree 4 := .split 2 30 node0 node88

private def node90 : MidTree 4 := .split 0 21 node89 node8

private def node91 : MidTree 4 := .split 3 13 node90 node1

private def node92 : MidTree 4 := .split 2 26 node0 node91

private def node93 : MidTree 4 := .split 0 17 node86 node92

private def node94 : MidTree 4 := .split 3 8 node76 node93

private def node95 : MidTree 4 := .split 2 17 node0 node94

private def node96 : MidTree 4 := .split 3 17 node95 node1

private def node97 : MidTree 4 := .endState node96

private def node98 : MidTree 4 := .split 3 17 node0 node1

private def node99 : MidTree 4 := .endState node98

private def node100 : MidTree 4 := .ask 10 ![node36, node97, node99, node4]

private def node101 : MidTree 4 := .endState node100

private def node102 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, .empty]

private def node103 : MidTree 4 := .split 3 13 node102 node1

private def node104 : MidTree 4 := .midState node7

private def node105 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node104]

private def node106 : MidTree 4 := .split 3 14 node0 node1

private def node107 : MidTree 4 := .endState node106

private def node108 : MidTree 4 := .ask 15 ![.empty, .empty, node107, .empty]

private def node109 : MidTree 4 := .split 2 31 node9 node9

private def node110 : MidTree 4 := .split 2 31 node16 node16

private def node111 : MidTree 4 := .split 3 3 node109 node110

private def node112 : MidTree 4 := .split 1 21 node111 node8

private def node113 : MidTree 4 := .split 2 28 node0 node112

private def node114 : MidTree 4 := .split 2 31 node25 node25

private def node115 : MidTree 4 := .split 3 11 node114 node1

private def node116 : MidTree 4 := .split 1 21 node115 node8

private def node117 : MidTree 4 := .split 2 28 node0 node116

private def node118 : MidTree 4 := .split 3 7 node113 node117

private def node119 : MidTree 4 := .split 1 17 node108 node118

private def node120 : MidTree 4 := .split 2 21 node0 node119

private def node121 : MidTree 4 := .split 3 14 node120 node1

private def node122 : MidTree 4 := .endState node121

private def node123 : MidTree 4 := .endState node102

private def node124 : MidTree 4 := .split 0 8 node77 node4

private def node125 : MidTree 4 := .split 1 11 node124 node124

private def node126 : MidTree 4 := .split 3 25 node125 node37

private def node127 : MidTree 4 := .split 0 14 node126 node4

private def node128 : MidTree 4 := .split 1 23 node77 node77

private def node129 : MidTree 4 := .split 0 8 node128 node4

private def node130 : MidTree 4 := .split 3 25 node129 node37

private def node131 : MidTree 4 := .split 0 14 node130 node4

private def node132 : MidTree 4 := .split 1 17 node127 node131

private def node133 : MidTree 4 := .split 3 16 node6 node132

private def node134 : MidTree 4 := .ask 15 ![.empty, .empty, node133, node37]

private def node135 : MidTree 4 := .midState node134

private def node136 : MidTree 4 := .split 0 4 node39 node4

private def node137 : MidTree 4 := .split 0 4 node38 node4

private def node138 : MidTree 4 := .split 1 15 node136 node137

private def node139 : MidTree 4 := .split 3 20 node6 node138

private def node140 : MidTree 4 := .split 0 5 node139 node4

private def node141 : MidTree 4 := .split 1 19 node137 node137

private def node142 : MidTree 4 := .split 3 20 node6 node141

private def node143 : MidTree 4 := .split 0 5 node142 node4

private def node144 : MidTree 4 := .split 1 17 node140 node143

private def node145 : MidTree 4 := .split 3 17 node6 node144

private def node146 : MidTree 4 := .split 0 8 node145 node4

private def node147 : MidTree 4 := .split 1 23 node137 node137

private def node148 : MidTree 4 := .split 3 20 node6 node147

private def node149 : MidTree 4 := .split 0 5 node148 node4

private def node150 : MidTree 4 := .split 1 27 node137 node137

private def node151 : MidTree 4 := .split 3 20 node6 node150

private def node152 : MidTree 4 := .split 0 5 node151 node4

private def node153 : MidTree 4 := .split 1 25 node149 node152

private def node154 : MidTree 4 := .split 3 17 node6 node153

private def node155 : MidTree 4 := .split 0 8 node154 node4

private def node156 : MidTree 4 := .split 1 21 node146 node155

private def node157 : MidTree 4 := .split 0 14 node156 node4

private def node158 : MidTree 4 := .split 3 11 node6 node157

private def node159 : MidTree 4 := .ask 15 ![.empty, .empty, node158, .empty]

private def node160 : MidTree 4 := .endState node159

private def node161 : MidTree 4 := .split 0 11 node135 node160

private def node162 : MidTree 4 := .split 1 21 node38 node38

private def node163 : MidTree 4 := .split 0 14 node162 node4

private def node164 : MidTree 4 := .split 3 14 node6 node163

private def node165 : MidTree 4 := .ask 15 ![.empty, .empty, node164, .empty]

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .split 0 11 node135 node166

private def node168 : MidTree 4 := .split 3 7 node161 node167

private def node169 : MidTree 4 := .split 2 21 node123 node168

private def node170 : MidTree 4 := .split 0 20 node7 node8

private def node171 : MidTree 4 := .split 2 31 node170 node170

private def node172 : MidTree 4 := .split 0 22 node171 node8

private def node173 : MidTree 4 := .split 0 20 node15 node8

private def node174 : MidTree 4 := .split 2 31 node173 node173

private def node175 : MidTree 4 := .split 0 22 node174 node8

private def node176 : MidTree 4 := .split 3 3 node172 node175

private def node177 : MidTree 4 := .split 2 28 node0 node176

private def node178 : MidTree 4 := .split 0 25 node177 node8

private def node179 : MidTree 4 := .split 0 20 node24 node8

private def node180 : MidTree 4 := .split 2 31 node179 node179

private def node181 : MidTree 4 := .split 3 11 node180 node1

private def node182 : MidTree 4 := .split 0 22 node181 node8

private def node183 : MidTree 4 := .split 2 28 node0 node182

private def node184 : MidTree 4 := .split 0 25 node183 node8

private def node185 : MidTree 4 := .split 3 7 node178 node184

private def node186 : MidTree 4 := .split 2 21 node0 node185

private def node187 : MidTree 4 := .endState node186

private def node188 : MidTree 4 := .split 0 18 node169 node187

private def node189 : MidTree 4 := .split 3 14 node188 node4

private def node190 : MidTree 4 := .ask 10 ![node122, node189, node107, node4]

private def node191 : MidTree 4 := .split 0 13 node105 node190

private def node192 : MidTree 4 := .split 3 13 node191 node1

private def node193 : MidTree 4 := .split 2 17 node103 node192

private def node194 : MidTree 4 := .endState node193

private def node195 : MidTree 4 := .split 1 17 node103 node22

private def node196 : MidTree 4 := .endState node195

private def node197 : MidTree 4 := .ask 8 ![node101, node194, node196, node4]

private def node198 : MidTree 4 := .endState node197

private def node199 : MidTree 4 := .ask 7 ![node198, node104, node6, .empty]

private def node200 : MidTree 4 := .endState node199

private def node201 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node200]

private def node202 : MidTree 4 := .endState node201

private def node203 : MidTree 4 := .ask 11 ![.empty, .empty, node99, node4]

private def node204 : MidTree 4 := .endState node203

private def node205 : MidTree 4 := .ask 11 ![node99, .empty, .empty, node6]

private def node206 : MidTree 4 := .endState node205

private def node207 : MidTree 4 := .ask 6 ![.empty, .empty, node99, node4]

private def node208 : MidTree 4 := .endState node207

private def node209 : MidTree 4 := .ask 10 ![.empty, node208, node99, node4]

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 2 ![node4, .empty, .empty, .empty]

private def node212 : MidTree 4 := .midState node211

private def node213 : MidTree 4 := .split 3 20 node0 node1

private def node214 : MidTree 4 := .split 1 17 node213 node213

private def node215 : MidTree 4 := .endState node214

private def node216 : MidTree 4 := .midState node0

private def node217 : MidTree 4 := .split 3 11 node216 node4

private def node218 : MidTree 4 := .split 1 6 node217 node217

private def node219 : MidTree 4 := .split 2 30 node6 node218

private def node220 : MidTree 4 := .split 2 30 node6 node217

private def node221 : MidTree 4 := .split 1 8 node219 node220

private def node222 : MidTree 4 := .split 3 13 node221 node4

private def node223 : MidTree 4 := .split 2 27 node6 node222

private def node224 : MidTree 4 := .split 1 14 node220 node220

private def node225 : MidTree 4 := .split 3 13 node224 node4

private def node226 : MidTree 4 := .split 2 27 node6 node225

private def node227 : MidTree 4 := .split 1 11 node223 node226

private def node228 : MidTree 4 := .split 3 9 node216 node227

private def node229 : MidTree 4 := .split 2 21 node6 node228

private def node230 : MidTree 4 := .split 1 20 node220 node220

private def node231 : MidTree 4 := .split 3 13 node230 node4

private def node232 : MidTree 4 := .split 2 27 node6 node231

private def node233 : MidTree 4 := .split 1 26 node220 node220

private def node234 : MidTree 4 := .split 3 13 node233 node4

private def node235 : MidTree 4 := .split 2 27 node6 node234

private def node236 : MidTree 4 := .split 1 23 node232 node235

private def node237 : MidTree 4 := .split 3 9 node216 node236

private def node238 : MidTree 4 := .split 2 21 node6 node237

private def node239 : MidTree 4 := .split 1 17 node229 node238

private def node240 : MidTree 4 := .split 3 17 node239 node4

private def node241 : MidTree 4 := .ask 2 ![node240, .empty, .empty, node216]

private def node242 : MidTree 4 := .midState node241

private def node243 : MidTree 4 := .split 2 24 node6 node242

private def node244 : MidTree 4 := .split 3 12 node216 node243

private def node245 : MidTree 4 := .split 1 9 node77 node77

private def node246 : MidTree 4 := .split 0 7 node245 node4

private def node247 : MidTree 4 := .split 3 25 node246 node37

private def node248 : MidTree 4 := .split 1 13 node247 node82

private def node249 : MidTree 4 := .split 0 13 node248 node4

private def node250 : MidTree 4 := .split 3 16 node6 node249

private def node251 : MidTree 4 := .ask 13 ![.empty, .empty, node250, node37]

private def node252 : MidTree 4 := .endState node251

private def node253 : MidTree 4 := .split 0 7 node244 node252

private def node254 : MidTree 4 := .split 2 17 node6 node253

private def node255 : MidTree 4 := .ask 11 ![.empty, .empty, .empty, node6]

private def node256 : MidTree 4 := .split 3 19 node0 node1

private def node257 : MidTree 4 := .endState node256

private def node258 : MidTree 4 := .ask 2 ![node257, .empty, .empty, .empty]

private def node259 : MidTree 4 := .split 2 14 node255 node258

private def node260 : MidTree 4 := .split 3 21 node0 node1

private def node261 : MidTree 4 := .endState node260

private def node262 : MidTree 4 := .ask 2 ![node261, .empty, .empty, .empty]

private def node263 : MidTree 4 := .split 2 14 node255 node262

private def node264 : MidTree 4 := .split 3 23 node259 node263

private def node265 : MidTree 4 := .split 0 3 node264 node1

private def node266 : MidTree 4 := .split 2 14 node255 node211

private def node267 : MidTree 4 := .split 0 3 node266 node1

private def node268 : MidTree 4 := .split 3 27 node265 node267

private def node269 : MidTree 4 := .split 2 10 node255 node268

private def node270 : MidTree 4 := .split 0 7 node269 node1

private def node271 : MidTree 4 := .endState node270

private def node272 : MidTree 4 := .split 3 12 node216 node4

private def node273 : MidTree 4 := .split 1 13 node272 node272

private def node274 : MidTree 4 := .split 2 20 node6 node273

private def node275 : MidTree 4 := .split 3 19 node274 node4

private def node276 : MidTree 4 := .ask 2 ![node275, .empty, .empty, .empty]

private def node277 : MidTree 4 := .endState node276

private def node278 : MidTree 4 := .split 2 24 node277 node242

private def node279 : MidTree 4 := .endState node211

private def node280 : MidTree 4 := .split 3 27 node278 node279

private def node281 : MidTree 4 := .split 0 7 node280 node4

private def node282 : MidTree 4 := .split 2 17 node271 node281

private def node283 : MidTree 4 := .split 3 19 node254 node282

private def node284 : MidTree 4 := .split 1 13 node255 node258

private def node285 : MidTree 4 := .split 1 13 node255 node211

private def node286 : MidTree 4 := .split 3 27 node284 node285

private def node287 : MidTree 4 := .split 0 7 node286 node1

private def node288 : MidTree 4 := .split 1 17 node287 node258

private def node289 : MidTree 4 := .split 3 19 node0 node288

private def node290 : MidTree 4 := .endState node289

private def node291 : MidTree 4 := .split 2 24 node123 node242

private def node292 : MidTree 4 := .split 0 7 node291 node4

private def node293 : MidTree 4 := .split 0 7 node243 node4

private def node294 : MidTree 4 := .split 1 17 node292 node293

private def node295 : MidTree 4 := .split 2 17 node6 node294

private def node296 : MidTree 4 := .ask 7 ![node37, node283, node290, node295]

private def node297 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node212]

private def node298 : MidTree 4 := .split 2 21 node296 node297

private def node299 : MidTree 4 := .split 0 8 node298 node1

private def node300 : MidTree 4 := .split 3 20 node0 node299

private def node301 : MidTree 4 := .split 0 16 node300 node213

private def node302 : MidTree 4 := .endState node301

private def node303 : MidTree 4 := .split 3 18 node0 node1

private def node304 : MidTree 4 := .endState node303

private def node305 : MidTree 4 := .ask 2 ![node304, .empty, .empty, node6]

private def node306 : MidTree 4 := .split 2 13 node255 node305

private def node307 : MidTree 4 := .split 0 4 node306 node1

private def node308 : MidTree 4 := .split 3 22 node0 node1

private def node309 : MidTree 4 := .endState node308

private def node310 : MidTree 4 := .ask 2 ![node309, .empty, .empty, .empty]

private def node311 : MidTree 4 := .split 2 13 node255 node310

private def node312 : MidTree 4 := .split 0 4 node311 node1

private def node313 : MidTree 4 := .split 3 26 node307 node312

private def node314 : MidTree 4 := .split 1 7 node272 node272

private def node315 : MidTree 4 := .split 2 30 node6 node314

private def node316 : MidTree 4 := .split 3 14 node315 node4

private def node317 : MidTree 4 := .split 1 11 node272 node272

private def node318 : MidTree 4 := .split 2 30 node6 node317

private def node319 : MidTree 4 := .split 3 14 node318 node4

private def node320 : MidTree 4 := .split 1 9 node316 node319

private def node321 : MidTree 4 := .split 2 27 node6 node320

private def node322 : MidTree 4 := .split 3 10 node216 node321

private def node323 : MidTree 4 := .split 1 15 node272 node272

private def node324 : MidTree 4 := .split 2 30 node6 node323

private def node325 : MidTree 4 := .split 3 14 node324 node4

private def node326 : MidTree 4 := .split 1 19 node272 node272

private def node327 : MidTree 4 := .split 2 30 node6 node326

private def node328 : MidTree 4 := .split 3 14 node327 node4

private def node329 : MidTree 4 := .split 1 17 node325 node328

private def node330 : MidTree 4 := .split 2 27 node6 node329

private def node331 : MidTree 4 := .split 3 10 node216 node330

private def node332 : MidTree 4 := .split 1 13 node322 node331

private def node333 : MidTree 4 := .split 2 21 node6 node332

private def node334 : MidTree 4 := .split 3 18 node333 node4

private def node335 : MidTree 4 := .ask 2 ![node334, .empty, .empty, node216]

private def node336 : MidTree 4 := .split 2 17 node313 node335

private def node337 : MidTree 4 := .split 0 8 node336 node1

private def node338 : MidTree 4 := .split 0 16 node337 node1

private def node339 : MidTree 4 := .split 3 17 node0 node338

private def node340 : MidTree 4 := .endState node339

private def node341 : MidTree 4 := .endState node213

private def node342 : MidTree 4 := .ask 2 ![node341, .empty, .empty, .empty]

private def node343 : MidTree 4 := .split 1 13 node255 node342

private def node344 : MidTree 4 := .split 3 22 node0 node343

private def node345 : MidTree 4 := .split 0 4 node344 node1

private def node346 : MidTree 4 := .split 1 13 node255 node310

private def node347 : MidTree 4 := .split 0 4 node346 node1

private def node348 : MidTree 4 := .split 3 26 node345 node347

private def node349 : MidTree 4 := .split 1 9 node255 node348

private def node350 : MidTree 4 := .split 0 8 node349 node1

private def node351 : MidTree 4 := .split 1 17 node350 node305

private def node352 : MidTree 4 := .split 0 16 node351 node1

private def node353 : MidTree 4 := .split 3 17 node0 node352

private def node354 : MidTree 4 := .endState node353

private def node355 : MidTree 4 := .ask 7 ![node99, node340, node354, node6]

private def node356 : MidTree 4 := .endState node355

private def node357 : MidTree 4 := .ask 8 ![node215, node302, node356, node6]

private def node358 : MidTree 4 := .endState node357

private def node359 : MidTree 4 := .ask 10 ![node4, node212, node358, .empty]

private def node360 : MidTree 4 := .endState node359

private def node361 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node360]

private def node362 : MidTree 4 := .endState node361

private def node363 : MidTree 4 := .ask 15 ![node210, .empty, node362, .empty]

private def node364 : MidTree 4 := .endState node363

private def node365 : MidTree 4 := .ask 7 ![node204, .empty, node206, node364]

private def node366 : MidTree 4 := .endState node365

private def node367 : MidTree 4 := .ask 7 ![node99, node206, .empty, node6]

private def node368 : MidTree 4 := .endState node367

private def node369 : MidTree 4 := .ask 10 ![.empty, node208, node3, node4]

private def node370 : MidTree 4 := .endState node369

private def node371 : MidTree 4 := .ask 2 ![node99, .empty, .empty, node6]

private def node372 : MidTree 4 := .endState node371

private def node373 : MidTree 4 := .ask 2 ![node202, .empty, node368, .empty]

private def node374 : MidTree 4 := .endState node373

private def node375 : MidTree 4 := .ask 10 ![node208, .empty, node372, node374]

private def node376 : MidTree 4 := .endState node375

private def node377 : MidTree 4 := .ask 15 ![node370, node376, node6, .empty]

private def node378 : MidTree 4 := .endState node377

private def node379 : MidTree 4 := .ask 2 ![node202, node366, node368, node378]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (equalGuardCells 17)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node379.checkMoves 17 (expand 0 0) (fun n => expand n 1)
    (fun n => expand n 2) 10 none (equalGuardCells 17) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound (S : Schedule 4) (h : Patrols S) (b d : ℝ) (hb : 0<b)
    (low : 5*b ≤ 3*d) (high : 4*d ≤ 7*b)
    (vs : S.v = ![b,b,b,d]) (left : ∀ i t, 6≤t → S.pos i t=0 → i=0 ∨ i=3)
    (right : ∀ i t, 6≤t → S.pos i t=S.L → i=2 ∨ i=3) : 2*S.L ≤ 3*b+d := by
  let α (r : Fin 2) : ℝ := (![(7*b-4*d)/4,d-(5/3)*b] : Fin 2 → ℝ) r / (3/1)
  have nn (r) : 0≤α r := by fin_cases r <;> norm_num [α] <;> linarith
  have posV (i) : 0<S.v i := by rw [vs]; fin_cases i <;> simp <;> linarith
  have bound := anchored_metric_bound (by decide : 0<17) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (by decide) (by decide) node379 10 dead S h α nn posV ?_ left right
  · simp only [Fin.sum_univ_two] at bound; norm_num [pos,α] at bound; linarith
  · intro g j i; rw [vs,Fin.sum_univ_two]; fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,α,cost,cost0,cost1,cost2] <;> linarith

end AnchoredFive

end Patrolling
