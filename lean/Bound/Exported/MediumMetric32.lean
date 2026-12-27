import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace MediumMetric32

private def cap : CenteredBox 4 := ![(1,63),(0,63),(1,64),(0,64)]

set_option maxRecDepth 100000

def pos (i : Fin 1) (j : Fin 33) : ℕ :=
  (#[#[0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[4,16,16,26]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64],
    #[25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,8,8,13]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 65) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64],
    #[7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64],
    #[13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,64,64,64,64,64,64,64,64,64,64,64,64,64,64]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 32 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 32 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 25 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 24 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .endState node0

private def node8 : MidTree 4 := .ask 16 ![.empty, node6, node7, .empty]

private def node9 : MidTree 4 := .endState node8

private def node10 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node9]

private def node11 : MidTree 4 := .endState node10

private def node12 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, .empty]

private def node13 : MidTree 4 := .split 3 32 node12 node1

private def node14 : MidTree 4 := .endState node13

private def node15 : MidTree 4 := .ask 18 ![.empty, node14, .empty, node7]

private def node16 : MidTree 4 := .endState node15

private def node17 : MidTree 4 := .split 3 32 node0 node1

private def node18 : MidTree 4 := .endState node17

private def node19 : MidTree 4 := .ask 14 ![.empty, .empty, node18, node4]

private def node20 : MidTree 4 := .endState node19

private def node21 : MidTree 4 := .midState node1

private def node22 : MidTree 4 := .ask 12 ![.empty, node21, .empty, .empty]

private def node23 : MidTree 4 := .ask 12 ![.empty, .empty, .empty, .empty]

private def node24 : MidTree 4 := .ask 24 ![.empty, .empty, node7, .empty]

private def node25 : MidTree 4 := .endState node24

private def node26 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node25]

private def node27 : MidTree 4 := .endState node26

private def node28 : MidTree 4 := .ask 8 ![.empty, node27, .empty, .empty]

private def node29 : MidTree 4 := .split 0 19 node23 node28

private def node30 : MidTree 4 := .split 2 44 node29 node29

private def node31 : MidTree 4 := .split 1 3 node30 node30

private def node32 : MidTree 4 := .ask 8 ![.empty, node4, .empty, .empty]

private def node33 : MidTree 4 := .split 0 19 node23 node32

private def node34 : MidTree 4 := .ask 13 ![.empty, .empty, .empty, .empty]

private def node35 : MidTree 4 := .split 2 44 node33 node34

private def node36 : MidTree 4 := .split 1 3 node35 node35

private def node37 : MidTree 4 := .split 3 55 node31 node36

private def node38 : MidTree 4 := .split 0 21 node37 node28

private def node39 : MidTree 4 := .split 2 52 node29 node29

private def node40 : MidTree 4 := .split 1 3 node39 node39

private def node41 : MidTree 4 := .split 3 55 node40 node34

private def node42 : MidTree 4 := .split 0 21 node41 node28

private def node43 : MidTree 4 := .split 2 48 node38 node42

private def node44 : MidTree 4 := .split 0 19 node22 node28

private def node45 : MidTree 4 := .split 2 44 node44 node44

private def node46 : MidTree 4 := .split 1 11 node45 node45

private def node47 : MidTree 4 := .ask 12 ![.empty, node4, .empty, .empty]

private def node48 : MidTree 4 := .split 0 19 node47 node32

private def node49 : MidTree 4 := .ask 14 ![.empty, .empty, .empty, .empty]

private def node50 : MidTree 4 := .split 2 44 node48 node49

private def node51 : MidTree 4 := .ask 13 ![.empty, node4, .empty, .empty]

private def node52 : MidTree 4 := .split 2 44 node48 node51

private def node53 : MidTree 4 := .split 1 11 node50 node52

private def node54 : MidTree 4 := .split 3 55 node46 node53

private def node55 : MidTree 4 := .split 0 21 node54 node28

private def node56 : MidTree 4 := .split 2 52 node44 node44

private def node57 : MidTree 4 := .split 1 11 node56 node56

private def node58 : MidTree 4 := .split 3 55 node57 node51

private def node59 : MidTree 4 := .split 0 21 node58 node28

private def node60 : MidTree 4 := .split 2 48 node55 node59

private def node61 : MidTree 4 := .split 1 7 node43 node60

private def node62 : MidTree 4 := .split 0 16 node22 node61

private def node63 : MidTree 4 := .split 1 15 node62 node1

private def node64 : MidTree 4 := .split 1 31 node63 node1

private def node65 : MidTree 4 := .midState node64

private def node66 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, node65]

private def node67 : MidTree 4 := .endState node66

private def node68 : MidTree 4 := .ask 24 ![.empty, node20, node67, .empty]

private def node69 : MidTree 4 := .endState node68

private def node70 : MidTree 4 := .ask 10 ![.empty, node11, node16, node69]

private def node71 : MidTree 4 := .endState node70

private def node72 : MidTree 4 := .ask 24 ![.empty, .empty, node18, node4]

private def node73 : MidTree 4 := .endState node72

private def node74 : MidTree 4 := .ask 16 ![.empty, node73, node18, node4]

private def node75 : MidTree 4 := .endState node74

private def node76 : MidTree 4 := .ask 13 ![node75, .empty, node18, node4]

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .split 0 20 node23 node28

private def node79 : MidTree 4 := .split 2 42 node78 node78

private def node80 : MidTree 4 := .split 0 20 node23 node32

private def node81 : MidTree 4 := .split 2 42 node80 node34

private def node82 : MidTree 4 := .split 3 53 node79 node81

private def node83 : MidTree 4 := .split 1 2 node82 node82

private def node84 : MidTree 4 := .split 0 21 node83 node28

private def node85 : MidTree 4 := .split 2 46 node78 node78

private def node86 : MidTree 4 := .split 3 53 node85 node34

private def node87 : MidTree 4 := .split 1 2 node86 node86

private def node88 : MidTree 4 := .split 0 21 node87 node28

private def node89 : MidTree 4 := .split 2 44 node84 node88

private def node90 : MidTree 4 := .split 0 20 node22 node28

private def node91 : MidTree 4 := .split 2 42 node90 node90

private def node92 : MidTree 4 := .split 0 20 node47 node32

private def node93 : MidTree 4 := .split 2 42 node92 node34

private def node94 : MidTree 4 := .split 3 53 node91 node93

private def node95 : MidTree 4 := .split 1 7 node82 node94

private def node96 : MidTree 4 := .split 0 21 node95 node28

private def node97 : MidTree 4 := .split 2 46 node90 node90

private def node98 : MidTree 4 := .split 3 53 node97 node34

private def node99 : MidTree 4 := .split 1 7 node86 node98

private def node100 : MidTree 4 := .split 0 21 node99 node28

private def node101 : MidTree 4 := .split 2 44 node96 node100

private def node102 : MidTree 4 := .split 1 4 node89 node101

private def node103 : MidTree 4 := .split 0 18 node22 node102

private def node104 : MidTree 4 := .split 2 50 node78 node78

private def node105 : MidTree 4 := .split 3 53 node104 node34

private def node106 : MidTree 4 := .split 1 2 node105 node105

private def node107 : MidTree 4 := .split 0 21 node106 node28

private def node108 : MidTree 4 := .split 3 53 node78 node34

private def node109 : MidTree 4 := .split 1 2 node108 node108

private def node110 : MidTree 4 := .split 0 21 node109 node28

private def node111 : MidTree 4 := .split 2 52 node107 node110

private def node112 : MidTree 4 := .split 2 50 node90 node90

private def node113 : MidTree 4 := .split 3 53 node112 node34

private def node114 : MidTree 4 := .split 1 7 node105 node113

private def node115 : MidTree 4 := .split 0 21 node114 node28

private def node116 : MidTree 4 := .split 3 53 node90 node34

private def node117 : MidTree 4 := .split 1 7 node108 node116

private def node118 : MidTree 4 := .split 0 21 node117 node28

private def node119 : MidTree 4 := .split 2 52 node115 node118

private def node120 : MidTree 4 := .split 1 4 node111 node119

private def node121 : MidTree 4 := .split 0 18 node22 node120

private def node122 : MidTree 4 := .split 2 48 node103 node121

private def node123 : MidTree 4 := .split 2 42 node92 node51

private def node124 : MidTree 4 := .split 3 53 node91 node123

private def node125 : MidTree 4 := .split 1 12 node124 node124

private def node126 : MidTree 4 := .split 0 21 node125 node28

private def node127 : MidTree 4 := .split 3 53 node97 node49

private def node128 : MidTree 4 := .split 3 53 node97 node51

private def node129 : MidTree 4 := .split 1 12 node127 node128

private def node130 : MidTree 4 := .split 0 21 node129 node28

private def node131 : MidTree 4 := .split 2 44 node126 node130

private def node132 : MidTree 4 := .split 1 17 node124 node1

private def node133 : MidTree 4 := .split 0 21 node132 node28

private def node134 : MidTree 4 := .split 1 17 node128 node1

private def node135 : MidTree 4 := .split 0 21 node134 node28

private def node136 : MidTree 4 := .split 2 44 node133 node135

private def node137 : MidTree 4 := .split 1 14 node131 node136

private def node138 : MidTree 4 := .split 0 18 node22 node137

private def node139 : MidTree 4 := .split 3 53 node112 node49

private def node140 : MidTree 4 := .split 3 53 node112 node51

private def node141 : MidTree 4 := .split 1 12 node139 node140

private def node142 : MidTree 4 := .split 0 21 node141 node28

private def node143 : MidTree 4 := .split 3 53 node90 node49

private def node144 : MidTree 4 := .split 3 53 node90 node51

private def node145 : MidTree 4 := .split 1 12 node143 node144

private def node146 : MidTree 4 := .split 0 21 node145 node28

private def node147 : MidTree 4 := .split 2 52 node142 node146

private def node148 : MidTree 4 := .split 1 17 node140 node1

private def node149 : MidTree 4 := .split 0 21 node148 node28

private def node150 : MidTree 4 := .split 1 17 node144 node1

private def node151 : MidTree 4 := .split 0 21 node150 node28

private def node152 : MidTree 4 := .split 2 52 node149 node151

private def node153 : MidTree 4 := .split 1 14 node147 node152

private def node154 : MidTree 4 := .split 0 18 node22 node153

private def node155 : MidTree 4 := .split 2 48 node138 node154

private def node156 : MidTree 4 := .split 1 9 node122 node155

private def node157 : MidTree 4 := .split 0 12 node22 node156

private def node158 : MidTree 4 := .split 1 19 node157 node1

private def node159 : MidTree 4 := .midState node158

private def node160 : MidTree 4 := .endState node32

private def node161 : MidTree 4 := .split 0 22 node159 node160

private def node162 : MidTree 4 := .split 1 31 node161 node4

private def node163 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, node162]

private def node164 : MidTree 4 := .endState node163

private def node165 : MidTree 4 := .ask 24 ![.empty, node77, node164, .empty]

private def node166 : MidTree 4 := .endState node165

private def node167 : MidTree 4 := .ask 8 ![node71, node27, .empty, node166]

private def node168 : MidTree 4 := .ask 13 ![.empty, .empty, node18, node4]

private def node169 : MidTree 4 := .endState node168

private def node170 : MidTree 4 := .split 3 38 node0 node1

private def node171 : MidTree 4 := .endState node170

private def node172 : MidTree 4 := .ask 16 ![.empty, node171, .empty, node7]

private def node173 : MidTree 4 := .endState node172

private def node174 : MidTree 4 := .ask 8 ![.empty, node4, node173, .empty]

private def node175 : MidTree 4 := .endState node174

private def node176 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, node175]

private def node177 : MidTree 4 := .endState node176

private def node178 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, .empty]

private def node179 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, .empty]

private def node180 : MidTree 4 := .endState node179

private def node181 : MidTree 4 := .ask 17 ![.empty, .empty, node180, .empty]

private def node182 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, node160]

private def node183 : MidTree 4 := .endState node182

private def node184 : MidTree 4 := .ask 24 ![.empty, .empty, node183, .empty]

private def node185 : MidTree 4 := .midState node0

private def node186 : MidTree 4 := .ask 20 ![.empty, .empty, node185, .empty]

private def node187 : MidTree 4 := .split 0 43 node184 node186

private def node188 : MidTree 4 := .split 3 8 node181 node187

private def node189 : MidTree 4 := .ask 20 ![.empty, .empty, node180, .empty]

private def node190 : MidTree 4 := .split 0 43 node24 node189

private def node191 : MidTree 4 := .split 3 8 node190 node187

private def node192 : MidTree 4 := .split 1 16 node188 node191

private def node193 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, .empty]

private def node194 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, .empty]

private def node195 : MidTree 4 := .split 0 43 node184 node194

private def node196 : MidTree 4 := .split 3 8 node193 node195

private def node197 : MidTree 4 := .split 0 43 node24 node194

private def node198 : MidTree 4 := .split 3 8 node197 node195

private def node199 : MidTree 4 := .split 1 16 node196 node198

private def node200 : MidTree 4 := .split 2 56 node192 node199

private def node201 : MidTree 4 := .split 0 48 node200 node186

private def node202 : MidTree 4 := .split 2 48 node0 node201

private def node203 : MidTree 4 := .split 2 32 node178 node202

private def node204 : MidTree 4 := .midState node203

private def node205 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node204]

private def node206 : MidTree 4 := .endState node205

private def node207 : MidTree 4 := .ask 16 ![.empty, node18, .empty, node7]

private def node208 : MidTree 4 := .endState node207

private def node209 : MidTree 4 := .ask 8 ![.empty, node206, node208, .empty]

private def node210 : MidTree 4 := .endState node209

private def node211 : MidTree 4 := .ask 21 ![.empty, node169, node177, node210]

private def node212 : MidTree 4 := .endState node211

private def node213 : MidTree 4 := .split 1 12 node187 node187

private def node214 : MidTree 4 := .split 2 49 node213 node213

private def node215 : MidTree 4 := .split 0 46 node214 node186

private def node216 : MidTree 4 := .split 1 20 node187 node187

private def node217 : MidTree 4 := .split 2 49 node216 node216

private def node218 : MidTree 4 := .split 0 46 node217 node186

private def node219 : MidTree 4 := .split 1 16 node215 node218

private def node220 : MidTree 4 := .split 1 12 node195 node195

private def node221 : MidTree 4 := .split 2 59 node213 node220

private def node222 : MidTree 4 := .split 0 46 node221 node186

private def node223 : MidTree 4 := .split 1 20 node195 node195

private def node224 : MidTree 4 := .split 2 59 node216 node223

private def node225 : MidTree 4 := .split 0 46 node224 node186

private def node226 : MidTree 4 := .split 1 16 node222 node225

private def node227 : MidTree 4 := .split 2 54 node219 node226

private def node228 : MidTree 4 := .split 0 52 node227 node186

private def node229 : MidTree 4 := .split 2 44 node0 node228

private def node230 : MidTree 4 := .midState node229

private def node231 : MidTree 4 := .split 0 42 node25 node230

private def node232 : MidTree 4 := .split 2 32 node7 node231

private def node233 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node232]

private def node234 : MidTree 4 := .endState node233

private def node235 : MidTree 4 := .ask 8 ![.empty, node18, .empty, node7]

private def node236 : MidTree 4 := .endState node235

private def node237 : MidTree 4 := .ask 16 ![.empty, node18, node236, node7]

private def node238 : MidTree 4 := .endState node237

private def node239 : MidTree 4 := .ask 18 ![node238, node18, .empty, node7]

private def node240 : MidTree 4 := .endState node239

private def node241 : MidTree 4 := .ask 8 ![.empty, node234, node240, .empty]

private def node242 : MidTree 4 := .endState node241

private def node243 : MidTree 4 := .ask 24 ![node212, .empty, node183, node242]

private def node244 : MidTree 4 := .split 0 32 node167 node243

private def node245 : MidTree 4 := .split 2 32 node0 node244

private def node246 : MidTree 4 := .ask 24 ![.empty, node169, node183, node21]

private def node247 : MidTree 4 := .midState node246

private def node248 : MidTree 4 := .midState node74

private def node249 : MidTree 4 := .ask 13 ![node248, .empty, node18, node4]

private def node250 : MidTree 4 := .endState node249

private def node251 : MidTree 4 := .split 3 28 node0 node1

private def node252 : MidTree 4 := .split 0 32 node251 node251

private def node253 : MidTree 4 := .endState node252

private def node254 : MidTree 4 := .ask 21 ![node247, node250, node253, node4]

private def node255 : MidTree 4 := .split 1 31 node245 node254

private def node256 : MidTree 4 := .ask 16 ![.empty, node14, .empty, node7]

private def node257 : MidTree 4 := .endState node256

private def node258 : MidTree 4 := .ask 8 ![.empty, node27, node257, node185]

private def node259 : MidTree 4 := .midState node258

private def node260 : MidTree 4 := .split 3 35 node0 node1

private def node261 : MidTree 4 := .split 0 32 node260 node260

private def node262 : MidTree 4 := .endState node261

private def node263 : MidTree 4 := .split 3 32 node178 node1

private def node264 : MidTree 4 := .endState node263

private def node265 : MidTree 4 := .ask 16 ![.empty, node264, node236, node7]

private def node266 : MidTree 4 := .midState node265

private def node267 : MidTree 4 := .ask 19 ![node266, node18, .empty, node7]

private def node268 : MidTree 4 := .endState node267

private def node269 : MidTree 4 := .ask 11 ![node259, node262, node268, node7]

private def node270 : MidTree 4 := .split 2 32 node269 node244

private def node271 : MidTree 4 := .split 1 31 node270 node1

private def node272 : MidTree 4 := .split 3 32 node255 node271

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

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
private theorem piece0 : checked node0 8 none ![(1,63),(0,31),(1,32),(0,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node11 6 (some (0,![(15,17),(0,55),(9,64),(0,64)])) ![(13,19),(20,20),(1,64),(0,64)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node16 6 (some (0,![(15,17),(0,55),(9,64),(0,64)])) ![(13,19),(0,63),(20,20),(0,64)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node20 5 (some (0,![(11,21),(0,63),(1,64),(7,33)])) ![(9,23),(48,48),(1,64),(0,45)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node22 4 none ![(7,16),(0,15),(41,55),(51,59)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node38 4 none ![(17,25),(0,7),(41,48),(51,59)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node42 4 none ![(17,25),(0,7),(49,55),(51,59)] := by decide

private theorem piece7 : checked node43 4 none ![(17,25),(0,7),(41,55),(51,59)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece8 : checked node55 4 none ![(17,25),(8,15),(41,48),(51,59)] := by decide

set_option maxHeartbeats 0 in
private theorem piece9 : checked node59 4 none ![(17,25),(8,15),(49,55),(51,59)] := by decide

private theorem piece10 : checked node60 4 none ![(17,25),(8,15),(41,55),(51,59)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece9 (by decide) (by decide))

private theorem piece11 : checked node61 4 none ![(17,25),(0,15),(41,55),(51,59)] := splitPiece (transfer piece7 (by decide) (by decide)) (transfer piece10 (by decide) (by decide))

private theorem piece12 : checked node62 4 none ![(7,25),(0,15),(41,55),(51,59)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece13 : checked node1 4 none ![(7,25),(16,31),(41,55),(51,59)] := by decide

private theorem piece14 : checked node63 4 none ![(7,25),(0,31),(41,55),(51,59)] := splitPiece (transfer piece12 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece15 : checked node1 4 none ![(7,25),(32,63),(41,55),(51,59)] := by decide

private theorem piece16 : checked node64 4 none ![(7,25),(0,63),(41,55),(51,59)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

private theorem piece17 : checked node65 4 (some (0,![(7,25),(0,63),(41,55),(0,59)])) ![(5,27),(0,63),(33,63),(64,64)] := midPiece (transfer piece16 (by decide) (by decide))

private theorem piece18 : checked node66 5 none ![(9,23),(0,63),(48,48),(0,45)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece17 (by decide) (by decide)

private theorem piece19 : checked node67 5 (some (0,![(11,21),(0,63),(1,64),(7,33)])) ![(9,23),(0,63),(48,48),(0,45)] := endPiece (transfer piece18 (by decide) (by decide))

private theorem piece20 : checked node68 6 none ![(13,19),(0,63),(1,64),(20,20)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece3 (by decide) (by decide)
  · exact transfer piece19 (by decide) (by decide)
  · trivial

private theorem piece21 : checked node69 6 (some (0,![(15,17),(0,55),(9,64),(0,64)])) ![(13,19),(0,63),(1,64),(20,20)] := endPiece (transfer piece20 (by decide) (by decide))

private theorem piece22 : checked node70 7 none ![(16,16),(0,47),(17,64),(0,57)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece21 (by decide) (by decide)

private theorem piece23 : checked node71 7 (some (0,![(1,33),(0,39),(25,64),(0,45)])) ![(16,16),(0,47),(17,64),(0,57)] := endPiece (transfer piece22 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece24 : checked node27 7 (some (0,![(1,33),(0,39),(25,64),(0,45)])) ![(1,35),(16,16),(17,64),(0,57)] := by decide

set_option maxHeartbeats 0 in
private theorem piece25 : checked node77 6 (some (0,![(1,37),(0,55),(9,64),(3,29)])) ![(1,39),(48,48),(1,64),(0,41)] := by decide

set_option maxHeartbeats 0 in
private theorem piece26 : checked node22 5 none ![(1,12),(0,19),(41,55),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece27 : checked node22 5 none ![(13,18),(0,9),(41,48),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece28 : checked node84 5 none ![(19,23),(0,4),(41,44),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece29 : checked node88 5 none ![(19,23),(0,4),(45,48),(51,55)] := by decide

private theorem piece30 : checked node89 5 none ![(19,23),(0,4),(41,48),(51,55)] := splitPiece (transfer piece28 (by decide) (by decide)) (transfer piece29 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece31 : checked node96 5 none ![(19,23),(5,9),(41,44),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node100 5 none ![(19,23),(5,9),(45,48),(51,55)] := by decide

private theorem piece33 : checked node101 5 none ![(19,23),(5,9),(41,48),(51,55)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

private theorem piece34 : checked node102 5 none ![(19,23),(0,9),(41,48),(51,55)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node103 5 none ![(13,23),(0,9),(41,48),(51,55)] := splitPiece (transfer piece27 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece36 : checked node22 5 none ![(13,18),(0,9),(49,55),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece37 : checked node111 5 none ![(19,23),(0,4),(49,55),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece38 : checked node119 5 none ![(19,23),(5,9),(49,55),(51,55)] := by decide

private theorem piece39 : checked node120 5 none ![(19,23),(0,9),(49,55),(51,55)] := splitPiece (transfer piece37 (by decide) (by decide)) (transfer piece38 (by decide) (by decide))

private theorem piece40 : checked node121 5 none ![(13,23),(0,9),(49,55),(51,55)] := splitPiece (transfer piece36 (by decide) (by decide)) (transfer piece39 (by decide) (by decide))

private theorem piece41 : checked node122 5 none ![(13,23),(0,9),(41,55),(51,55)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece42 : checked node22 5 none ![(13,18),(10,19),(41,48),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece43 : checked node126 5 none ![(19,23),(10,14),(41,44),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece44 : checked node130 5 none ![(19,23),(10,14),(45,48),(51,55)] := by decide

private theorem piece45 : checked node131 5 none ![(19,23),(10,14),(41,48),(51,55)] := splitPiece (transfer piece43 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece46 : checked node136 5 none ![(19,23),(15,19),(41,48),(51,55)] := by decide

private theorem piece47 : checked node137 5 none ![(19,23),(10,19),(41,48),(51,55)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

private theorem piece48 : checked node138 5 none ![(13,23),(10,19),(41,48),(51,55)] := splitPiece (transfer piece42 (by decide) (by decide)) (transfer piece47 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece49 : checked node22 5 none ![(13,18),(10,19),(49,55),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece50 : checked node147 5 none ![(19,23),(10,14),(49,55),(51,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece51 : checked node152 5 none ![(19,23),(15,19),(49,55),(51,55)] := by decide

private theorem piece52 : checked node153 5 none ![(19,23),(10,19),(49,55),(51,55)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

private theorem piece53 : checked node154 5 none ![(13,23),(10,19),(49,55),(51,55)] := splitPiece (transfer piece49 (by decide) (by decide)) (transfer piece52 (by decide) (by decide))

private theorem piece54 : checked node155 5 none ![(13,23),(10,19),(41,55),(51,55)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece53 (by decide) (by decide))

private theorem piece55 : checked node156 5 none ![(13,23),(0,19),(41,55),(51,55)] := splitPiece (transfer piece41 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

private theorem piece56 : checked node157 5 none ![(1,23),(0,19),(41,55),(51,55)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece55 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece57 : checked node1 5 none ![(1,23),(20,39),(41,55),(51,55)] := by decide

private theorem piece58 : checked node158 5 none ![(1,23),(0,39),(41,55),(51,55)] := splitPiece (transfer piece56 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

private theorem piece59 : checked node159 5 (some (0,![(1,41),(0,63),(41,55),(0,55)])) ![(1,22),(0,31),(33,63),(64,64)] := midPiece (transfer piece58 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece60 : checked node160 5 (some (0,![(1,41),(0,63),(41,55),(0,55)])) ![(23,43),(0,31),(33,63),(64,64)] := by decide

private theorem piece61 : checked node161 5 (some (0,![(1,41),(0,63),(41,55),(0,55)])) ![(1,43),(0,31),(33,63),(64,64)] := splitPiece (transfer piece59 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece62 : checked node4 5 (some (0,![(1,41),(0,63),(41,55),(0,55)])) ![(1,43),(32,63),(33,63),(64,64)] := by decide

private theorem piece63 : checked node162 5 (some (0,![(1,41),(0,63),(41,55),(0,55)])) ![(1,43),(0,63),(33,63),(64,64)] := splitPiece (transfer piece61 (by decide) (by decide)) (transfer piece62 (by decide) (by decide))

private theorem piece64 : checked node163 6 none ![(1,39),(0,63),(48,48),(0,41)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece63 (by decide) (by decide)

private theorem piece65 : checked node164 6 (some (0,![(1,37),(0,55),(9,64),(3,29)])) ![(1,39),(0,63),(48,48),(0,41)] := endPiece (transfer piece64 (by decide) (by decide))

private theorem piece66 : checked node165 7 none ![(1,35),(0,47),(17,64),(16,16)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece25 (by decide) (by decide)
  · exact transfer piece65 (by decide) (by decide)
  · trivial

private theorem piece67 : checked node166 7 (some (0,![(1,33),(0,39),(25,64),(0,45)])) ![(1,35),(0,47),(17,64),(16,16)] := endPiece (transfer piece66 (by decide) (by decide))

private theorem piece68 : checked node167 8 none ![(1,32),(0,31),(33,64),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece23 (by decide) (by decide)
  · exact transfer piece24 (by decide) (by decide)
  · trivial
  · exact transfer piece67 (by decide) (by decide)

set_option maxHeartbeats 0 in
private theorem piece69 : checked node169 6 (some (0,![(47,49),(0,55),(9,64),(0,64)])) ![(45,51),(42,42),(1,64),(0,64)] := by decide

set_option maxHeartbeats 0 in
private theorem piece70 : checked node177 6 (some (0,![(47,49),(0,55),(9,64),(0,64)])) ![(45,51),(0,63),(42,42),(0,64)] := by decide

set_option maxHeartbeats 0 in
private theorem piece71 : checked node210 6 (some (0,![(47,49),(0,55),(9,64),(0,64)])) ![(45,51),(0,63),(1,64),(42,42)] := by decide

private theorem piece72 : checked node211 7 none ![(48,48),(0,47),(17,64),(0,57)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece69 (by decide) (by decide)
  · exact transfer piece70 (by decide) (by decide)
  · exact transfer piece71 (by decide) (by decide)

private theorem piece73 : checked node212 7 (some (0,![(31,63),(0,39),(25,64),(0,45)])) ![(48,48),(0,47),(17,64),(0,57)] := endPiece (transfer piece72 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece74 : checked node183 7 (some (0,![(31,63),(0,39),(25,64),(0,45)])) ![(29,63),(0,47),(48,48),(0,57)] := by decide

set_option maxHeartbeats 0 in
private theorem piece75 : checked node7 5 (some (0,![(23,63),(9,23),(1,64),(9,64)])) ![(21,63),(1,31),(1,32),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece76 : checked node25 5 (some (0,![(23,63),(9,23),(1,64),(9,64)])) ![(21,42),(1,31),(33,64),(0,0)] := by decide

set_option maxHeartbeats 0 in
private theorem piece77 : checked node0 5 none ![(41,63),(9,23),(25,44),(9,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece78 : checked node215 5 none ![(41,52),(9,16),(45,54),(9,13)] := by decide

set_option maxHeartbeats 0 in
private theorem piece79 : checked node218 5 none ![(41,52),(17,23),(45,54),(9,13)] := by decide

private theorem piece80 : checked node219 5 none ![(41,52),(9,23),(45,54),(9,13)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece79 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece81 : checked node226 5 none ![(41,52),(9,23),(55,64),(9,13)] := by decide

private theorem piece82 : checked node227 5 none ![(41,52),(9,23),(45,64),(9,13)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece81 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece83 : checked node186 5 none ![(53,63),(9,23),(45,64),(9,13)] := by decide

private theorem piece84 : checked node228 5 none ![(41,63),(9,23),(45,64),(9,13)] := splitPiece (transfer piece82 (by decide) (by decide)) (transfer piece83 (by decide) (by decide))

private theorem piece85 : checked node229 5 none ![(41,63),(9,23),(25,64),(9,13)] := splitPiece (transfer piece77 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node230 5 (some (0,![(23,63),(9,23),(1,64),(9,64)])) ![(43,63),(1,31),(33,64),(0,0)] := midPiece (transfer piece85 (by decide) (by decide))

private theorem piece87 : checked node231 5 (some (0,![(23,63),(9,23),(1,64),(9,64)])) ![(21,63),(1,31),(33,64),(0,0)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece86 (by decide) (by decide))

private theorem piece88 : checked node232 5 (some (0,![(23,63),(9,23),(1,64),(9,64)])) ![(21,63),(1,31),(1,64),(0,0)] := splitPiece (transfer piece75 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

private theorem piece89 : checked node233 6 none ![(25,63),(16,16),(1,64),(23,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece88 (by decide) (by decide)

private theorem piece90 : checked node234 6 (some (0,![(27,63),(0,55),(9,64),(35,61)])) ![(25,63),(16,16),(1,64),(23,64)] := endPiece (transfer piece89 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece91 : checked node240 6 (some (0,![(27,63),(0,55),(9,64),(35,61)])) ![(25,63),(0,63),(16,16),(23,64)] := by decide

private theorem piece92 : checked node241 7 none ![(29,63),(0,47),(17,64),(48,48)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece90 (by decide) (by decide)
  · exact transfer piece91 (by decide) (by decide)
  · trivial

private theorem piece93 : checked node242 7 (some (0,![(31,63),(0,39),(25,64),(0,45)])) ![(29,63),(0,47),(17,64),(48,48)] := endPiece (transfer piece92 (by decide) (by decide))

private theorem piece94 : checked node243 8 none ![(33,63),(0,31),(33,64),(0,32)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece73 (by decide) (by decide)
  · trivial
  · exact transfer piece74 (by decide) (by decide)
  · exact transfer piece93 (by decide) (by decide)

private theorem piece95 : checked node244 8 none ![(1,63),(0,31),(33,64),(0,32)] := splitPiece (transfer piece68 (by decide) (by decide)) (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node245 8 none ![(1,63),(0,31),(1,64),(0,32)] := splitPiece (transfer piece0 (by decide) (by decide)) (transfer piece95 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece97 : checked node254 8 none ![(1,63),(32,63),(1,64),(0,32)] := by decide

private theorem piece98 : checked node255 8 none ![(1,63),(0,63),(1,64),(0,32)] := splitPiece (transfer piece96 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece99 : checked node269 8 none ![(1,63),(0,31),(1,32),(33,64)] := by decide

private theorem piece100 : checked node70 7 none ![(16,16),(0,47),(17,64),(7,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece1 (by decide) (by decide)
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece21 (by decide) (by decide)

private theorem piece101 : checked node71 7 (some (0,![(1,33),(0,39),(25,64),(19,64)])) ![(16,16),(0,47),(17,64),(7,64)] := endPiece (transfer piece100 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece102 : checked node27 7 (some (0,![(1,33),(0,39),(25,64),(19,64)])) ![(1,35),(16,16),(17,64),(7,64)] := by decide

private theorem piece103 : checked node166 7 (some (0,![(1,33),(0,39),(25,64),(19,64)])) ![(1,35),(0,47),(17,64),(16,16)] := endPiece (transfer piece66 (by decide) (by decide))

private theorem piece104 : checked node167 8 none ![(1,32),(0,31),(33,64),(33,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece101 (by decide) (by decide)
  · exact transfer piece102 (by decide) (by decide)
  · trivial
  · exact transfer piece103 (by decide) (by decide)

private theorem piece105 : checked node211 7 none ![(48,48),(0,47),(17,64),(7,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece69 (by decide) (by decide)
  · exact transfer piece70 (by decide) (by decide)
  · exact transfer piece71 (by decide) (by decide)

private theorem piece106 : checked node212 7 (some (0,![(31,63),(0,39),(25,64),(19,64)])) ![(48,48),(0,47),(17,64),(7,64)] := endPiece (transfer piece105 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece107 : checked node183 7 (some (0,![(31,63),(0,39),(25,64),(19,64)])) ![(29,63),(0,47),(48,48),(7,64)] := by decide

private theorem piece108 : checked node242 7 (some (0,![(31,63),(0,39),(25,64),(19,64)])) ![(29,63),(0,47),(17,64),(48,48)] := endPiece (transfer piece92 (by decide) (by decide))

private theorem piece109 : checked node243 8 none ![(33,63),(0,31),(33,64),(33,64)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece106 (by decide) (by decide)
  · trivial
  · exact transfer piece107 (by decide) (by decide)
  · exact transfer piece108 (by decide) (by decide)

private theorem piece110 : checked node244 8 none ![(1,63),(0,31),(33,64),(33,64)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece109 (by decide) (by decide))

private theorem piece111 : checked node270 8 none ![(1,63),(0,31),(1,64),(33,64)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece112 : checked node1 8 none ![(1,63),(32,63),(1,64),(33,64)] := by decide

private theorem piece113 : checked node271 8 none ![(1,63),(0,63),(1,64),(33,64)] := splitPiece (transfer piece111 (by decide) (by decide)) (transfer piece112 (by decide) (by decide))

private theorem piece114 : checked node272 8 none ![(1,63),(0,63),(1,64),(0,64)] := splitPiece (transfer piece98 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

private theorem dead : checked node272 8 none (cap) := transfer piece114 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 33), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 32),
    0 < lo g j i c → pos r (MetricCell.clip 32 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 32),
    hi g j i c < 64 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 32 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 1 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![4,16,16,26] : Fin 4 → ℝ) i) : 2*L ≤ 64*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<32) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g; norm_num [theta])
    (by intro g; fin_cases g; norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node272 8 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g; fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 1 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(8/1:ℝ)*a ∨ U<(2/1:ℝ)*c ∨ U<(16/13:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r⟩ := no
  have t := bound w (2*U/64) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end MediumMetric32

end Patrolling
