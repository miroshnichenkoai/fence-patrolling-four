import Bound.AnchoredMetric
import Bound.MetricCutoffs
import Bound.ProbeRosters

namespace Patrolling

namespace CrossMetric34

private def cap : CenteredBox 4 := ![(0,67),(1,67),(1,68),(0,68)]

def pos (i : Fin 1) (j : Fin 35) : ℕ :=
  (#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34]][i.val]! : Array ℕ)[j.val]!

private def cost0 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[2,6,10,16]][i.val]! : Array ℕ)[j.val]!

private def lo0 (i : Fin 4) (j : Fin 69) : ℕ :=
  (#[#[0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65],
    #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37]][i.val]! : Array ℕ)[j.val]!

private def hi0 (i : Fin 4) (j : Fin 69) : ℕ :=
  (#[#[3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68],
    #[11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68,68,68,68,68,68,68],
    #[19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68],
    #[31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68]][i.val]! : Array ℕ)[j.val]!

private def cost1 (i : Fin 1) (j : Fin 4) : ℕ :=
  (#[#[1,3,5,8]][i.val]! : Array ℕ)[j.val]!

private def lo1 (i : Fin 4) (j : Fin 69) : ℕ :=
  (#[#[0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67],
    #[0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63],
    #[0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59],
    #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53]][i.val]! : Array ℕ)[j.val]!

private def hi1 (i : Fin 4) (j : Fin 69) : ℕ :=
  (#[#[1,3,3,5,5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68],
    #[5,7,7,9,9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68],
    #[9,11,11,13,13,15,15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68,68,68,68,68],
    #[15,17,17,19,19,21,21,23,23,25,25,27,27,29,29,31,31,33,33,35,35,37,37,39,39,41,41,43,43,45,45,47,47,49,49,51,51,53,53,55,55,57,57,59,59,61,61,63,63,65,65,67,67,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68]][i.val]! : Array ℕ)[j.val]!

private def cost : Fin 1 → Fin 3 → Fin 1 → Fin 4 → ℕ := ![![cost0,cost1,cost1]]

private def lo : Fin 1 → Fin 3 → Fin 4 → MetricCell 34 → ℕ := ![![lo0,lo1,lo1]]

private def hi : Fin 1 → Fin 3 → Fin 4 → MetricCell 34 → ℕ := ![![hi0,hi1,hi1]]

private def angle (n : ℕ) : Fin 1 := ⟨n % 1, Nat.mod_lt _ (by decide)⟩

private noncomputable def theta : Fin 1 → ℝ := ![1/2]

private def node0 : MidTree 4 := .ask 34 ![.empty, .empty, .empty, .empty]

private def node1 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, .empty]

private def node2 : MidTree 4 := .split 3 34 node0 node1

private def node3 : MidTree 4 := .endState node2

private def node4 : MidTree 4 := .endState node1

private def node5 : MidTree 4 := .ask 16 ![.empty, .empty, node3, node4]

private def node6 : MidTree 4 := .endState node5

private def node7 : MidTree 4 := .ask 22 ![.empty, node6, node3, node4]

private def node8 : MidTree 4 := .endState node7

private def node9 : MidTree 4 := .midState node1

private def node10 : MidTree 4 := .ask 3 ![node9, .empty, .empty, .empty]

private def node11 : MidTree 4 := .midState node10

private def node12 : MidTree 4 := .ask 34 ![.empty, .empty, .empty, node11]

private def node13 : MidTree 4 := .endState node12

private def node14 : MidTree 4 := .endState node0

private def node15 : MidTree 4 := .ask 2 ![node3, .empty, .empty, node14]

private def node16 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, .empty]

private def node17 : MidTree 4 := .midState node16

private def node18 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node17]

private def node19 : MidTree 4 := .split 2 28 node15 node18

private def node20 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, .empty]

private def node21 : MidTree 4 := .ask 33 ![.empty, .empty, .empty, .empty]

private def node22 : MidTree 4 := .split 3 34 node21 node1

private def node23 : MidTree 4 := .split 1 22 node22 node22

private def node24 : MidTree 4 := .split 2 10 node23 node23

private def node25 : MidTree 4 := .split 3 30 node16 node24

private def node26 : MidTree 4 := .split 1 30 node22 node22

private def node27 : MidTree 4 := .split 2 10 node26 node26

private def node28 : MidTree 4 := .split 3 30 node16 node27

private def node29 : MidTree 4 := .split 1 26 node25 node28

private def node30 : MidTree 4 := .split 2 21 node23 node23

private def node31 : MidTree 4 := .split 3 30 node16 node30

private def node32 : MidTree 4 := .split 2 21 node26 node26

private def node33 : MidTree 4 := .split 3 30 node16 node32

private def node34 : MidTree 4 := .split 1 26 node31 node33

private def node35 : MidTree 4 := .split 2 15 node29 node34

private def node36 : MidTree 4 := .split 1 37 node22 node22

private def node37 : MidTree 4 := .split 2 10 node36 node36

private def node38 : MidTree 4 := .split 1 44 node22 node22

private def node39 : MidTree 4 := .split 2 10 node38 node38

private def node40 : MidTree 4 := .split 1 40 node37 node39

private def node41 : MidTree 4 := .split 3 30 node16 node40

private def node42 : MidTree 4 := .split 2 21 node36 node36

private def node43 : MidTree 4 := .split 2 21 node38 node38

private def node44 : MidTree 4 := .split 1 40 node42 node43

private def node45 : MidTree 4 := .split 3 30 node16 node44

private def node46 : MidTree 4 := .split 2 15 node41 node45

private def node47 : MidTree 4 := .split 1 33 node35 node46

private def node48 : MidTree 4 := .split 3 22 node20 node47

private def node49 : MidTree 4 := .split 2 32 node23 node23

private def node50 : MidTree 4 := .split 3 30 node16 node49

private def node51 : MidTree 4 := .split 2 32 node26 node26

private def node52 : MidTree 4 := .split 3 30 node16 node51

private def node53 : MidTree 4 := .split 1 26 node50 node52

private def node54 : MidTree 4 := .split 1 22 node2 node2

private def node55 : MidTree 4 := .split 2 42 node23 node54

private def node56 : MidTree 4 := .split 3 30 node0 node55

private def node57 : MidTree 4 := .split 1 30 node2 node2

private def node58 : MidTree 4 := .split 2 42 node26 node57

private def node59 : MidTree 4 := .split 3 30 node0 node58

private def node60 : MidTree 4 := .split 1 26 node56 node59

private def node61 : MidTree 4 := .split 2 37 node53 node60

private def node62 : MidTree 4 := .split 2 32 node36 node36

private def node63 : MidTree 4 := .split 2 32 node38 node38

private def node64 : MidTree 4 := .split 1 40 node62 node63

private def node65 : MidTree 4 := .split 3 30 node16 node64

private def node66 : MidTree 4 := .split 1 37 node2 node2

private def node67 : MidTree 4 := .split 2 42 node36 node66

private def node68 : MidTree 4 := .split 1 44 node2 node2

private def node69 : MidTree 4 := .split 2 42 node38 node68

private def node70 : MidTree 4 := .split 1 40 node67 node69

private def node71 : MidTree 4 := .split 3 30 node0 node70

private def node72 : MidTree 4 := .split 2 37 node65 node71

private def node73 : MidTree 4 := .split 1 33 node61 node72

private def node74 : MidTree 4 := .split 3 22 node0 node73

private def node75 : MidTree 4 := .split 2 26 node48 node74

private def node76 : MidTree 4 := .split 3 37 node75 node1

private def node77 : MidTree 4 := .endState node76

private def node78 : MidTree 4 := .ask 2 ![node77, .empty, .empty, .empty]

private def node79 : MidTree 4 := .ask 32 ![.empty, .empty, .empty, .empty]

private def node80 : MidTree 4 := .split 3 31 node79 node1

private def node81 : MidTree 4 := .split 2 30 node80 node80

private def node82 : MidTree 4 := .split 3 40 node81 node1

private def node83 : MidTree 4 := .midState node82

private def node84 : MidTree 4 := .ask 3 ![node83, .empty, .empty, .empty]

private def node85 : MidTree 4 := .split 2 28 node78 node84

private def node86 : MidTree 4 := .split 3 37 node19 node85

private def node87 : MidTree 4 := .split 0 4 node86 node1

private def node88 : MidTree 4 := .split 1 28 node22 node22

private def node89 : MidTree 4 := .split 2 10 node88 node88

private def node90 : MidTree 4 := .split 3 30 node16 node89

private def node91 : MidTree 4 := .split 1 36 node22 node22

private def node92 : MidTree 4 := .split 2 10 node91 node91

private def node93 : MidTree 4 := .split 3 30 node16 node92

private def node94 : MidTree 4 := .split 1 32 node90 node93

private def node95 : MidTree 4 := .split 2 21 node88 node88

private def node96 : MidTree 4 := .split 3 30 node16 node95

private def node97 : MidTree 4 := .split 2 21 node91 node91

private def node98 : MidTree 4 := .split 3 30 node16 node97

private def node99 : MidTree 4 := .split 1 32 node96 node98

private def node100 : MidTree 4 := .split 2 15 node94 node99

private def node101 : MidTree 4 := .split 1 43 node22 node22

private def node102 : MidTree 4 := .split 2 10 node101 node101

private def node103 : MidTree 4 := .split 1 50 node22 node22

private def node104 : MidTree 4 := .split 2 10 node103 node103

private def node105 : MidTree 4 := .split 1 46 node102 node104

private def node106 : MidTree 4 := .split 3 30 node21 node105

private def node107 : MidTree 4 := .split 2 21 node101 node101

private def node108 : MidTree 4 := .split 2 21 node103 node103

private def node109 : MidTree 4 := .split 1 46 node107 node108

private def node110 : MidTree 4 := .split 3 30 node21 node109

private def node111 : MidTree 4 := .split 2 15 node106 node110

private def node112 : MidTree 4 := .split 1 39 node100 node111

private def node113 : MidTree 4 := .split 3 22 node21 node112

private def node114 : MidTree 4 := .split 2 32 node88 node88

private def node115 : MidTree 4 := .split 3 30 node16 node114

private def node116 : MidTree 4 := .split 2 32 node91 node91

private def node117 : MidTree 4 := .split 3 30 node16 node116

private def node118 : MidTree 4 := .split 1 32 node115 node117

private def node119 : MidTree 4 := .split 1 28 node2 node2

private def node120 : MidTree 4 := .split 2 42 node88 node119

private def node121 : MidTree 4 := .split 3 30 node0 node120

private def node122 : MidTree 4 := .split 1 36 node2 node2

private def node123 : MidTree 4 := .split 2 42 node91 node122

private def node124 : MidTree 4 := .split 3 30 node0 node123

private def node125 : MidTree 4 := .split 1 32 node121 node124

private def node126 : MidTree 4 := .split 2 37 node118 node125

private def node127 : MidTree 4 := .split 2 32 node101 node101

private def node128 : MidTree 4 := .split 2 32 node103 node103

private def node129 : MidTree 4 := .split 1 46 node127 node128

private def node130 : MidTree 4 := .split 3 30 node21 node129

private def node131 : MidTree 4 := .split 1 43 node2 node2

private def node132 : MidTree 4 := .split 2 42 node101 node131

private def node133 : MidTree 4 := .split 1 50 node2 node2

private def node134 : MidTree 4 := .split 2 42 node103 node133

private def node135 : MidTree 4 := .split 1 46 node132 node134

private def node136 : MidTree 4 := .split 3 30 node0 node135

private def node137 : MidTree 4 := .split 2 37 node130 node136

private def node138 : MidTree 4 := .split 1 39 node126 node137

private def node139 : MidTree 4 := .split 3 22 node0 node138

private def node140 : MidTree 4 := .split 2 26 node113 node139

private def node141 : MidTree 4 := .split 3 37 node140 node1

private def node142 : MidTree 4 := .endState node141

private def node143 : MidTree 4 := .ask 2 ![node142, .empty, .empty, .empty]

private def node144 : MidTree 4 := .split 2 28 node143 node84

private def node145 : MidTree 4 := .split 3 37 node19 node144

private def node146 : MidTree 4 := .split 0 4 node145 node1

private def node147 : MidTree 4 := .split 1 36 node87 node146

private def node148 : MidTree 4 := .split 3 32 node79 node1

private def node149 : MidTree 4 := .split 1 30 node148 node148

private def node150 : MidTree 4 := .split 2 29 node149 node149

private def node151 : MidTree 4 := .split 3 27 node20 node150

private def node152 : MidTree 4 := .split 1 42 node148 node148

private def node153 : MidTree 4 := .split 2 29 node152 node152

private def node154 : MidTree 4 := .split 3 27 node20 node153

private def node155 : MidTree 4 := .split 1 36 node151 node154

private def node156 : MidTree 4 := .split 3 32 node0 node1

private def node157 : MidTree 4 := .split 2 41 node148 node156

private def node158 : MidTree 4 := .split 1 30 node157 node157

private def node159 : MidTree 4 := .split 3 27 node0 node158

private def node160 : MidTree 4 := .split 1 42 node156 node156

private def node161 : MidTree 4 := .split 2 41 node152 node160

private def node162 : MidTree 4 := .split 3 27 node0 node161

private def node163 : MidTree 4 := .split 1 36 node159 node162

private def node164 : MidTree 4 := .split 2 35 node155 node163

private def node165 : MidTree 4 := .split 3 37 node164 node1

private def node166 : MidTree 4 := .midState node165

private def node167 : MidTree 4 := .midState node0

private def node168 : MidTree 4 := .ask 3 ![node166, .empty, .empty, node167]

private def node169 : MidTree 4 := .split 2 31 node147 node168

private def node170 : MidTree 4 := .ask 29 ![.empty, .empty, .empty, .empty]

private def node171 : MidTree 4 := .split 1 26 node148 node148

private def node172 : MidTree 4 := .split 2 15 node171 node171

private def node173 : MidTree 4 := .split 3 25 node170 node172

private def node174 : MidTree 4 := .split 1 40 node148 node148

private def node175 : MidTree 4 := .split 2 15 node174 node174

private def node176 : MidTree 4 := .split 3 25 node20 node175

private def node177 : MidTree 4 := .split 1 33 node173 node176

private def node178 : MidTree 4 := .split 1 26 node156 node156

private def node179 : MidTree 4 := .split 2 37 node171 node178

private def node180 : MidTree 4 := .split 3 25 node0 node179

private def node181 : MidTree 4 := .split 1 40 node156 node156

private def node182 : MidTree 4 := .split 2 37 node174 node181

private def node183 : MidTree 4 := .split 3 25 node0 node182

private def node184 : MidTree 4 := .split 1 33 node180 node183

private def node185 : MidTree 4 := .split 2 26 node177 node184

private def node186 : MidTree 4 := .split 3 39 node185 node1

private def node187 : MidTree 4 := .endState node186

private def node188 : MidTree 4 := .ask 2 ![node187, .empty, .empty, .empty]

private def node189 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, .empty]

private def node190 : MidTree 4 := .split 2 28 node188 node189

private def node191 : MidTree 4 := .split 3 36 node0 node1

private def node192 : MidTree 4 := .split 1 26 node191 node191

private def node193 : MidTree 4 := .split 2 15 node192 node192

private def node194 : MidTree 4 := .split 3 29 node16 node193

private def node195 : MidTree 4 := .split 1 40 node191 node191

private def node196 : MidTree 4 := .split 2 15 node195 node195

private def node197 : MidTree 4 := .split 3 29 node16 node196

private def node198 : MidTree 4 := .split 1 33 node194 node197

private def node199 : MidTree 4 := .split 2 37 node192 node192

private def node200 : MidTree 4 := .split 3 29 node0 node199

private def node201 : MidTree 4 := .split 2 37 node195 node195

private def node202 : MidTree 4 := .split 3 29 node0 node201

private def node203 : MidTree 4 := .split 1 33 node200 node202

private def node204 : MidTree 4 := .split 2 26 node198 node203

private def node205 : MidTree 4 := .split 3 42 node204 node1

private def node206 : MidTree 4 := .endState node205

private def node207 : MidTree 4 := .ask 2 ![node206, .empty, .empty, .empty]

private def node208 : MidTree 4 := .split 2 28 node207 node189

private def node209 : MidTree 4 := .split 3 47 node190 node208

private def node210 : MidTree 4 := .split 0 4 node209 node1

private def node211 : MidTree 4 := .split 1 32 node148 node148

private def node212 : MidTree 4 := .split 2 15 node211 node211

private def node213 : MidTree 4 := .split 3 25 node170 node212

private def node214 : MidTree 4 := .split 3 32 node21 node1

private def node215 : MidTree 4 := .split 1 46 node148 node214

private def node216 : MidTree 4 := .split 2 15 node215 node215

private def node217 : MidTree 4 := .split 3 25 node21 node216

private def node218 : MidTree 4 := .split 1 39 node213 node217

private def node219 : MidTree 4 := .split 1 32 node156 node156

private def node220 : MidTree 4 := .split 2 37 node211 node219

private def node221 : MidTree 4 := .split 3 25 node0 node220

private def node222 : MidTree 4 := .split 1 46 node156 node156

private def node223 : MidTree 4 := .split 2 37 node215 node222

private def node224 : MidTree 4 := .split 3 25 node0 node223

private def node225 : MidTree 4 := .split 1 39 node221 node224

private def node226 : MidTree 4 := .split 2 26 node218 node225

private def node227 : MidTree 4 := .split 3 39 node226 node1

private def node228 : MidTree 4 := .endState node227

private def node229 : MidTree 4 := .ask 2 ![node228, .empty, .empty, .empty]

private def node230 : MidTree 4 := .split 2 28 node229 node189

private def node231 : MidTree 4 := .split 1 32 node191 node191

private def node232 : MidTree 4 := .split 2 15 node231 node231

private def node233 : MidTree 4 := .split 3 29 node16 node232

private def node234 : MidTree 4 := .split 1 46 node191 node191

private def node235 : MidTree 4 := .split 2 15 node234 node234

private def node236 : MidTree 4 := .split 3 29 node21 node235

private def node237 : MidTree 4 := .split 1 39 node233 node236

private def node238 : MidTree 4 := .split 2 37 node231 node231

private def node239 : MidTree 4 := .split 3 29 node0 node238

private def node240 : MidTree 4 := .split 2 37 node234 node234

private def node241 : MidTree 4 := .split 3 29 node0 node240

private def node242 : MidTree 4 := .split 1 39 node239 node241

private def node243 : MidTree 4 := .split 2 26 node237 node242

private def node244 : MidTree 4 := .split 3 42 node243 node1

private def node245 : MidTree 4 := .endState node244

private def node246 : MidTree 4 := .ask 2 ![node245, .empty, .empty, .empty]

private def node247 : MidTree 4 := .split 2 28 node246 node189

private def node248 : MidTree 4 := .split 3 47 node230 node247

private def node249 : MidTree 4 := .split 0 4 node248 node1

private def node250 : MidTree 4 := .split 1 36 node210 node249

private def node251 : MidTree 4 := .split 0 4 node189 node1

private def node252 : MidTree 4 := .split 1 36 node251 node251

private def node253 : MidTree 4 := .split 2 31 node250 node252

private def node254 : MidTree 4 := .split 3 42 node169 node253

private def node255 : MidTree 4 := .midState node254

private def node256 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, .empty]

private def node257 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, .empty]

private def node258 : MidTree 4 := .split 2 30 node251 node257

private def node259 : MidTree 4 := .split 1 27 node258 node258

private def node260 : MidTree 4 := .split 0 2 node256 node259

private def node261 : MidTree 4 := .split 2 32 node260 node257

private def node262 : MidTree 4 := .split 1 33 node258 node258

private def node263 : MidTree 4 := .split 0 2 node256 node262

private def node264 : MidTree 4 := .split 2 32 node263 node257

private def node265 : MidTree 4 := .split 1 30 node261 node264

private def node266 : MidTree 4 := .split 0 5 node265 node1

private def node267 : MidTree 4 := .split 0 5 node257 node1

private def node268 : MidTree 4 := .split 2 35 node266 node267

private def node269 : MidTree 4 := .split 1 39 node258 node258

private def node270 : MidTree 4 := .split 0 2 node256 node269

private def node271 : MidTree 4 := .split 2 32 node270 node257

private def node272 : MidTree 4 := .split 1 45 node258 node258

private def node273 : MidTree 4 := .split 0 2 node256 node272

private def node274 : MidTree 4 := .split 2 32 node273 node257

private def node275 : MidTree 4 := .split 1 42 node271 node274

private def node276 : MidTree 4 := .split 0 5 node275 node1

private def node277 : MidTree 4 := .ask 8 ![.empty, .empty, .empty, .empty]

private def node278 : MidTree 4 := .split 2 35 node276 node277

private def node279 : MidTree 4 := .split 1 36 node268 node278

private def node280 : MidTree 4 := .endState node279

private def node281 : MidTree 4 := .split 2 28 node255 node280

private def node282 : MidTree 4 := .split 2 48 node267 node267

private def node283 : MidTree 4 := .split 1 36 node282 node277

private def node284 : MidTree 4 := .split 2 62 node267 node267

private def node285 : MidTree 4 := .split 1 36 node284 node277

private def node286 : MidTree 4 := .split 2 55 node283 node285

private def node287 : MidTree 4 := .endState node286

private def node288 : MidTree 4 := .split 2 41 node281 node287

private def node289 : MidTree 4 := .ask 24 ![.empty, .empty, node13, node288]

private def node290 : MidTree 4 := .split 2 34 node0 node289

private def node291 : MidTree 4 := .endState node290

private def node292 : MidTree 4 := .ask 18 ![.empty, node291, node14, .empty]

private def node293 : MidTree 4 := .endState node292

private def node294 : MidTree 4 := .ask 2 ![.empty, .empty, .empty, node293]

private def node295 : MidTree 4 := .endState node294

private def node296 : MidTree 4 := .endState node22

private def node297 : MidTree 4 := .ask 22 ![.empty, .empty, node296, node4]

private def node298 : MidTree 4 := .endState node297

private def node299 : MidTree 4 := .split 3 31 node0 node1

private def node300 : MidTree 4 := .endState node299

private def node301 : MidTree 4 := .ask 16 ![.empty, node298, node300, node4]

private def node302 : MidTree 4 := .endState node301

private def node303 : MidTree 4 := .midState node191

private def node304 : MidTree 4 := .midState node21

private def node305 : MidTree 4 := .ask 3 ![node303, .empty, .empty, node304]

private def node306 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node167]

private def node307 : MidTree 4 := .split 1 26 node251 node251

private def node308 : MidTree 4 := .split 3 49 node307 node307

private def node309 : MidTree 4 := .split 2 31 node308 node257

private def node310 : MidTree 4 := .split 0 2 node256 node309

private def node311 : MidTree 4 := .split 1 30 node251 node251

private def node312 : MidTree 4 := .split 3 49 node311 node311

private def node313 : MidTree 4 := .split 2 31 node312 node257

private def node314 : MidTree 4 := .split 0 2 node256 node313

private def node315 : MidTree 4 := .split 1 28 node310 node314

private def node316 : MidTree 4 := .split 3 53 node251 node251

private def node317 : MidTree 4 := .split 1 26 node316 node316

private def node318 : MidTree 4 := .split 2 31 node317 node257

private def node319 : MidTree 4 := .split 0 2 node256 node318

private def node320 : MidTree 4 := .split 1 30 node316 node316

private def node321 : MidTree 4 := .split 2 31 node320 node257

private def node322 : MidTree 4 := .split 0 2 node256 node321

private def node323 : MidTree 4 := .split 1 28 node319 node322

private def node324 : MidTree 4 := .split 3 51 node315 node323

private def node325 : MidTree 4 := .split 2 34 node324 node257

private def node326 : MidTree 4 := .split 1 34 node251 node251

private def node327 : MidTree 4 := .split 3 49 node326 node326

private def node328 : MidTree 4 := .split 2 31 node327 node257

private def node329 : MidTree 4 := .split 0 2 node256 node328

private def node330 : MidTree 4 := .split 3 49 node251 node251

private def node331 : MidTree 4 := .split 2 31 node330 node257

private def node332 : MidTree 4 := .split 0 2 node256 node331

private def node333 : MidTree 4 := .split 1 36 node329 node332

private def node334 : MidTree 4 := .split 1 34 node316 node316

private def node335 : MidTree 4 := .split 2 31 node334 node257

private def node336 : MidTree 4 := .split 0 2 node256 node335

private def node337 : MidTree 4 := .split 2 31 node316 node257

private def node338 : MidTree 4 := .split 0 2 node256 node337

private def node339 : MidTree 4 := .split 1 36 node336 node338

private def node340 : MidTree 4 := .split 3 51 node333 node339

private def node341 : MidTree 4 := .split 2 34 node340 node257

private def node342 : MidTree 4 := .split 1 32 node325 node341

private def node343 : MidTree 4 := .split 2 40 node342 node257

private def node344 : MidTree 4 := .midState node343

private def node345 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, node344]

private def node346 : MidTree 4 := .split 2 38 node306 node345

private def node347 : MidTree 4 := .split 1 32 node314 node332

private def node348 : MidTree 4 := .split 1 32 node322 node338

private def node349 : MidTree 4 := .split 3 51 node347 node348

private def node350 : MidTree 4 := .split 2 34 node349 node257

private def node351 : MidTree 4 := .split 1 38 node331 node331

private def node352 : MidTree 4 := .split 0 2 node256 node351

private def node353 : MidTree 4 := .split 1 38 node337 node337

private def node354 : MidTree 4 := .split 0 2 node256 node353

private def node355 : MidTree 4 := .split 3 51 node352 node354

private def node356 : MidTree 4 := .split 2 34 node355 node257

private def node357 : MidTree 4 := .split 1 35 node350 node356

private def node358 : MidTree 4 := .split 2 40 node357 node257

private def node359 : MidTree 4 := .midState node358

private def node360 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, node359]

private def node361 : MidTree 4 := .split 2 38 node306 node360

private def node362 : MidTree 4 := .split 1 33 node346 node361

private def node363 : MidTree 4 := .split 3 36 node0 node362

private def node364 : MidTree 4 := .split 0 4 node363 node1

private def node365 : MidTree 4 := .split 1 33 node330 node330

private def node366 : MidTree 4 := .split 2 31 node365 node257

private def node367 : MidTree 4 := .split 0 2 node256 node366

private def node368 : MidTree 4 := .split 1 33 node316 node316

private def node369 : MidTree 4 := .split 2 31 node368 node257

private def node370 : MidTree 4 := .split 0 2 node256 node369

private def node371 : MidTree 4 := .split 3 51 node367 node370

private def node372 : MidTree 4 := .split 1 37 node251 node251

private def node373 : MidTree 4 := .split 3 49 node372 node372

private def node374 : MidTree 4 := .split 2 31 node373 node257

private def node375 : MidTree 4 := .split 0 2 node256 node374

private def node376 : MidTree 4 := .split 1 37 node316 node316

private def node377 : MidTree 4 := .split 2 31 node376 node257

private def node378 : MidTree 4 := .split 0 2 node256 node377

private def node379 : MidTree 4 := .split 3 51 node375 node378

private def node380 : MidTree 4 := .split 1 35 node371 node379

private def node381 : MidTree 4 := .split 2 34 node380 node257

private def node382 : MidTree 4 := .split 1 41 node251 node251

private def node383 : MidTree 4 := .split 3 49 node382 node382

private def node384 : MidTree 4 := .split 2 31 node383 node257

private def node385 : MidTree 4 := .split 0 2 node256 node384

private def node386 : MidTree 4 := .split 1 45 node251 node251

private def node387 : MidTree 4 := .split 3 49 node386 node386

private def node388 : MidTree 4 := .split 2 31 node387 node257

private def node389 : MidTree 4 := .split 0 2 node256 node388

private def node390 : MidTree 4 := .split 1 43 node385 node389

private def node391 : MidTree 4 := .split 1 41 node316 node316

private def node392 : MidTree 4 := .split 2 31 node391 node257

private def node393 : MidTree 4 := .split 0 2 node256 node392

private def node394 : MidTree 4 := .split 1 45 node316 node316

private def node395 : MidTree 4 := .split 2 31 node394 node257

private def node396 : MidTree 4 := .split 0 2 node256 node395

private def node397 : MidTree 4 := .split 1 43 node393 node396

private def node398 : MidTree 4 := .split 3 51 node390 node397

private def node399 : MidTree 4 := .split 2 34 node398 node257

private def node400 : MidTree 4 := .split 1 39 node381 node399

private def node401 : MidTree 4 := .split 2 40 node400 node257

private def node402 : MidTree 4 := .midState node401

private def node403 : MidTree 4 := .ask 31 ![.empty, .empty, .empty, node402]

private def node404 : MidTree 4 := .split 2 38 node306 node403

private def node405 : MidTree 4 := .split 3 36 node0 node404

private def node406 : MidTree 4 := .split 0 4 node405 node1

private def node407 : MidTree 4 := .split 1 36 node364 node406

private def node408 : MidTree 4 := .split 2 35 node305 node407

private def node409 : MidTree 4 := .split 2 35 node252 node252

private def node410 : MidTree 4 := .split 3 40 node408 node409

private def node411 : MidTree 4 := .split 0 9 node410 node1

private def node412 : MidTree 4 := .midState node411

private def node413 : MidTree 4 := .split 2 37 node251 node251

private def node414 : MidTree 4 := .ask 7 ![.empty, .empty, .empty, .empty]

private def node415 : MidTree 4 := .split 2 37 node251 node414

private def node416 : MidTree 4 := .split 1 30 node413 node415

private def node417 : MidTree 4 := .split 0 9 node416 node1

private def node418 : MidTree 4 := .split 1 42 node251 node251

private def node419 : MidTree 4 := .split 2 37 node418 node414

private def node420 : MidTree 4 := .split 0 9 node419 node1

private def node421 : MidTree 4 := .split 1 36 node417 node420

private def node422 : MidTree 4 := .endState node421

private def node423 : MidTree 4 := .split 2 31 node412 node422

private def node424 : MidTree 4 := .split 0 18 node423 node4

private def node425 : MidTree 4 := .split 1 30 node251 node414

private def node426 : MidTree 4 := .split 2 50 node425 node425

private def node427 : MidTree 4 := .split 0 9 node426 node1

private def node428 : MidTree 4 := .split 0 9 node414 node1

private def node429 : MidTree 4 := .split 1 36 node427 node428

private def node430 : MidTree 4 := .split 2 62 node251 node251

private def node431 : MidTree 4 := .split 1 30 node430 node414

private def node432 : MidTree 4 := .split 0 9 node431 node1

private def node433 : MidTree 4 := .split 1 36 node432 node428

private def node434 : MidTree 4 := .split 2 56 node429 node433

private def node435 : MidTree 4 := .split 0 18 node434 node1

private def node436 : MidTree 4 := .endState node435

private def node437 : MidTree 4 := .split 2 43 node424 node436

private def node438 : MidTree 4 := .ask 24 ![.empty, .empty, node13, node437]

private def node439 : MidTree 4 := .split 2 38 node79 node438

private def node440 : MidTree 4 := .ask 24 ![node8, .empty, node300, node4]

private def node441 : MidTree 4 := .split 0 33 node439 node440

private def node442 : MidTree 4 := .endState node441

private def node443 : MidTree 4 := .ask 18 ![node302, node442, node14, .empty]

private def node444 : MidTree 4 := .endState node443

private def node445 : MidTree 4 := .ask 0 ![node295, .empty, .empty, node444]

private def node446 : MidTree 4 := .endState node445

private def node447 : MidTree 4 := .endState node191

private def node448 : MidTree 4 := .ask 2 ![node447, .empty, .empty, .empty]

private def node449 : MidTree 4 := .split 2 28 node448 node18

private def node450 : MidTree 4 := .split 0 3 node449 node1

private def node451 : MidTree 4 := .split 3 36 node0 node450

private def node452 : MidTree 4 := .split 1 36 node451 node451

private def node453 : MidTree 4 := .ask 5 ![.empty, .empty, .empty, node167]

private def node454 : MidTree 4 := .split 2 31 node452 node453

private def node455 : MidTree 4 := .split 0 6 node454 node1

private def node456 : MidTree 4 := .split 1 26 node80 node80

private def node457 : MidTree 4 := .split 2 15 node456 node456

private def node458 : MidTree 4 := .split 2 15 node80 node80

private def node459 : MidTree 4 := .split 1 33 node457 node458

private def node460 : MidTree 4 := .split 3 23 node20 node459

private def node461 : MidTree 4 := .split 1 26 node299 node299

private def node462 : MidTree 4 := .split 2 37 node456 node461

private def node463 : MidTree 4 := .split 2 37 node80 node299

private def node464 : MidTree 4 := .split 1 33 node462 node463

private def node465 : MidTree 4 := .split 3 23 node0 node464

private def node466 : MidTree 4 := .split 2 26 node460 node465

private def node467 : MidTree 4 := .split 3 38 node466 node1

private def node468 : MidTree 4 := .endState node467

private def node469 : MidTree 4 := .ask 2 ![node468, .empty, .empty, .empty]

private def node470 : MidTree 4 := .split 2 28 node469 node189

private def node471 : MidTree 4 := .split 0 3 node470 node1

private def node472 : MidTree 4 := .split 1 32 node80 node80

private def node473 : MidTree 4 := .split 2 15 node472 node472

private def node474 : MidTree 4 := .split 3 31 node21 node1

private def node475 : MidTree 4 := .split 2 15 node474 node474

private def node476 : MidTree 4 := .split 1 39 node473 node475

private def node477 : MidTree 4 := .split 3 23 node21 node476

private def node478 : MidTree 4 := .split 1 32 node299 node299

private def node479 : MidTree 4 := .split 2 37 node472 node478

private def node480 : MidTree 4 := .split 2 37 node474 node299

private def node481 : MidTree 4 := .split 1 39 node479 node480

private def node482 : MidTree 4 := .split 3 23 node0 node481

private def node483 : MidTree 4 := .split 2 26 node477 node482

private def node484 : MidTree 4 := .split 3 38 node483 node1

private def node485 : MidTree 4 := .endState node484

private def node486 : MidTree 4 := .ask 2 ![node485, .empty, .empty, .empty]

private def node487 : MidTree 4 := .split 2 28 node486 node189

private def node488 : MidTree 4 := .split 0 3 node487 node1

private def node489 : MidTree 4 := .split 1 36 node471 node488

private def node490 : MidTree 4 := .split 0 3 node189 node1

private def node491 : MidTree 4 := .split 1 36 node490 node490

private def node492 : MidTree 4 := .split 2 31 node489 node491

private def node493 : MidTree 4 := .split 0 6 node492 node1

private def node494 : MidTree 4 := .split 3 40 node455 node493

private def node495 : MidTree 4 := .midState node494

private def node496 : MidTree 4 := .split 1 30 node490 node490

private def node497 : MidTree 4 := .ask 6 ![.empty, .empty, .empty, .empty]

private def node498 : MidTree 4 := .split 2 35 node496 node497

private def node499 : MidTree 4 := .split 0 7 node498 node1

private def node500 : MidTree 4 := .split 1 42 node490 node490

private def node501 : MidTree 4 := .split 2 35 node500 node497

private def node502 : MidTree 4 := .split 0 7 node501 node1

private def node503 : MidTree 4 := .split 1 36 node499 node502

private def node504 : MidTree 4 := .endState node503

private def node505 : MidTree 4 := .split 2 28 node495 node504

private def node506 : MidTree 4 := .split 0 7 node497 node1

private def node507 : MidTree 4 := .split 1 36 node506 node506

private def node508 : MidTree 4 := .split 2 55 node507 node507

private def node509 : MidTree 4 := .endState node508

private def node510 : MidTree 4 := .split 2 41 node505 node509

private def node511 : MidTree 4 := .ask 24 ![.empty, .empty, node13, node510]

private def node512 : MidTree 4 := .split 2 34 node79 node511

private def node513 : MidTree 4 := .endState node512

private def node514 : MidTree 4 := .endState node79

private def node515 : MidTree 4 := .ask 18 ![.empty, node513, node514, .empty]

private def node516 : MidTree 4 := .endState node515

private def node517 : MidTree 4 := .ask 0 ![.empty, .empty, .empty, node516]

private def node518 : MidTree 4 := .endState node517

private def node519 : MidTree 4 := .ask 20 ![.empty, .empty, node14, .empty]

private def node520 : MidTree 4 := .ask 23 ![.empty, .empty, node14, .empty]

private def node521 : MidTree 4 := .ask 18 ![.empty, .empty, node14, .empty]

private def node522 : MidTree 4 := .split 0 42 node520 node521

private def node523 : MidTree 4 := .ask 19 ![.empty, .empty, node14, .empty]

private def node524 : MidTree 4 := .ask 24 ![.empty, .empty, node14, .empty]

private def node525 : MidTree 4 := .split 0 44 node524 node519

private def node526 : MidTree 4 := .split 1 25 node523 node525

private def node527 : MidTree 4 := .split 2 50 node526 node526

private def node528 : MidTree 4 := .split 0 46 node527 node519

private def node529 : MidTree 4 := .split 1 22 node521 node528

private def node530 : MidTree 4 := .split 2 46 node21 node529

private def node531 : MidTree 4 := .split 0 42 node520 node530

private def node532 : MidTree 4 := .split 1 16 node522 node531

private def node533 : MidTree 4 := .ask 16 ![.empty, .empty, .empty, node4]

private def node534 : MidTree 4 := .split 0 42 node520 node533

private def node535 : MidTree 4 := .ask 17 ![.empty, .empty, .empty, node4]

private def node536 : MidTree 4 := .ask 19 ![.empty, .empty, .empty, .empty]

private def node537 : MidTree 4 := .split 1 25 node536 node525

private def node538 : MidTree 4 := .split 2 57 node526 node537

private def node539 : MidTree 4 := .split 0 46 node538 node519

private def node540 : MidTree 4 := .split 1 22 node535 node539

private def node541 : MidTree 4 := .ask 18 ![.empty, .empty, .empty, .empty]

private def node542 : MidTree 4 := .ask 20 ![.empty, .empty, .empty, .empty]

private def node543 : MidTree 4 := .split 0 44 node524 node542

private def node544 : MidTree 4 := .split 1 25 node536 node543

private def node545 : MidTree 4 := .split 2 65 node544 node544

private def node546 : MidTree 4 := .split 0 46 node545 node542

private def node547 : MidTree 4 := .split 1 22 node541 node546

private def node548 : MidTree 4 := .split 2 61 node540 node547

private def node549 : MidTree 4 := .split 0 42 node520 node548

private def node550 : MidTree 4 := .split 1 16 node534 node549

private def node551 : MidTree 4 := .split 2 53 node532 node550

private def node552 : MidTree 4 := .split 0 50 node551 node519

private def node553 : MidTree 4 := .split 2 38 node0 node552

private def node554 : MidTree 4 := .split 0 33 node519 node553

private def node555 : MidTree 4 := .endState node554

private def node556 : MidTree 4 := .ask 2 ![node518, .empty, .empty, node555]

private def node557 : MidTree 4 := .endState node556

private def node558 : MidTree 4 := .ask 8 ![node9, node557, .empty, .empty]

private def node559 : MidTree 4 := .endState node558

private def node560 : MidTree 4 := .ask 24 ![node8, node446, .empty, node559]

private def node561 : MidTree 4 := .endState node560

private def node562 : MidTree 4 := .ask 17 ![node296, .empty, .empty, node14]

private def node563 : MidTree 4 := .midState node562

private def node564 : MidTree 4 := .ask 2 ![node518, .empty, node563, .empty]

private def node565 : MidTree 4 := .endState node564

private def node566 : MidTree 4 := .split 1 34 node191 node191

private def node567 : MidTree 4 := .endState node566

private def node568 : MidTree 4 := .midState node22

private def node569 : MidTree 4 := .endState node15

private def node570 : MidTree 4 := .endState node20

private def node571 : MidTree 4 := .endState node16

private def node572 : MidTree 4 := .ask 4 ![.empty, .empty, .empty, node304]

private def node573 : MidTree 4 := .ask 3 ![.empty, .empty, .empty, node167]

private def node574 : MidTree 4 := .midState node189

private def node575 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node574]

private def node576 : MidTree 4 := .split 2 38 node573 node575

private def node577 : MidTree 4 := .split 1 32 node576 node576

private def node578 : MidTree 4 := .split 0 1 node577 node577

private def node579 : MidTree 4 := .split 3 47 node490 node490

private def node580 : MidTree 4 := .split 2 31 node579 node257

private def node581 : MidTree 4 := .split 1 28 node580 node580

private def node582 : MidTree 4 := .split 2 31 node490 node257

private def node583 : MidTree 4 := .split 1 28 node582 node582

private def node584 : MidTree 4 := .split 3 50 node581 node583

private def node585 : MidTree 4 := .split 2 34 node584 node257

private def node586 : MidTree 4 := .split 1 34 node580 node580

private def node587 : MidTree 4 := .split 1 34 node582 node582

private def node588 : MidTree 4 := .split 3 50 node586 node587

private def node589 : MidTree 4 := .split 2 34 node588 node257

private def node590 : MidTree 4 := .split 1 31 node585 node589

private def node591 : MidTree 4 := .split 2 39 node590 node257

private def node592 : MidTree 4 := .midState node591

private def node593 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node592]

private def node594 : MidTree 4 := .split 2 38 node306 node593

private def node595 : MidTree 4 := .split 1 30 node580 node580

private def node596 : MidTree 4 := .split 1 30 node582 node582

private def node597 : MidTree 4 := .split 3 50 node595 node596

private def node598 : MidTree 4 := .split 2 34 node597 node257

private def node599 : MidTree 4 := .split 1 36 node580 node580

private def node600 : MidTree 4 := .split 1 36 node582 node582

private def node601 : MidTree 4 := .split 3 50 node599 node600

private def node602 : MidTree 4 := .split 2 34 node601 node257

private def node603 : MidTree 4 := .split 1 33 node598 node602

private def node604 : MidTree 4 := .split 2 39 node603 node257

private def node605 : MidTree 4 := .midState node604

private def node606 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node605]

private def node607 : MidTree 4 := .split 2 38 node306 node606

private def node608 : MidTree 4 := .split 1 32 node594 node607

private def node609 : MidTree 4 := .split 0 2 node578 node608

private def node610 : MidTree 4 := .split 1 35 node576 node576

private def node611 : MidTree 4 := .split 0 1 node610 node610

private def node612 : MidTree 4 := .split 1 32 node580 node580

private def node613 : MidTree 4 := .split 1 32 node582 node582

private def node614 : MidTree 4 := .split 3 50 node612 node613

private def node615 : MidTree 4 := .split 2 34 node614 node257

private def node616 : MidTree 4 := .split 1 38 node580 node580

private def node617 : MidTree 4 := .split 1 38 node582 node582

private def node618 : MidTree 4 := .split 3 50 node616 node617

private def node619 : MidTree 4 := .split 2 34 node618 node257

private def node620 : MidTree 4 := .split 1 35 node615 node619

private def node621 : MidTree 4 := .split 2 39 node620 node257

private def node622 : MidTree 4 := .midState node621

private def node623 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node622]

private def node624 : MidTree 4 := .split 2 38 node306 node623

private def node625 : MidTree 4 := .split 1 33 node580 node580

private def node626 : MidTree 4 := .split 1 33 node582 node582

private def node627 : MidTree 4 := .split 3 50 node625 node626

private def node628 : MidTree 4 := .split 2 34 node627 node257

private def node629 : MidTree 4 := .split 3 50 node580 node582

private def node630 : MidTree 4 := .split 2 34 node629 node257

private def node631 : MidTree 4 := .split 1 36 node628 node630

private def node632 : MidTree 4 := .split 2 39 node631 node257

private def node633 : MidTree 4 := .midState node632

private def node634 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node633]

private def node635 : MidTree 4 := .split 2 38 node306 node634

private def node636 : MidTree 4 := .split 1 35 node624 node635

private def node637 : MidTree 4 := .split 0 2 node611 node636

private def node638 : MidTree 4 := .split 1 33 node609 node637

private def node639 : MidTree 4 := .split 3 36 node0 node638

private def node640 : MidTree 4 := .split 2 36 node572 node639

private def node641 : MidTree 4 := .split 0 4 node640 node1

private def node642 : MidTree 4 := .split 1 38 node576 node576

private def node643 : MidTree 4 := .split 0 1 node642 node642

private def node644 : MidTree 4 := .split 0 1 node576 node576

private def node645 : MidTree 4 := .split 1 39 node643 node644

private def node646 : MidTree 4 := .split 1 40 node580 node580

private def node647 : MidTree 4 := .split 1 40 node582 node582

private def node648 : MidTree 4 := .split 3 50 node646 node647

private def node649 : MidTree 4 := .split 2 34 node648 node257

private def node650 : MidTree 4 := .split 1 37 node589 node649

private def node651 : MidTree 4 := .split 2 39 node650 node257

private def node652 : MidTree 4 := .midState node651

private def node653 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node652]

private def node654 : MidTree 4 := .split 2 38 node306 node653

private def node655 : MidTree 4 := .split 1 42 node580 node580

private def node656 : MidTree 4 := .split 1 42 node582 node582

private def node657 : MidTree 4 := .split 3 50 node655 node656

private def node658 : MidTree 4 := .split 2 34 node657 node257

private def node659 : MidTree 4 := .split 1 39 node602 node658

private def node660 : MidTree 4 := .split 2 39 node659 node257

private def node661 : MidTree 4 := .midState node660

private def node662 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node661]

private def node663 : MidTree 4 := .split 2 38 node306 node662

private def node664 : MidTree 4 := .split 1 38 node654 node663

private def node665 : MidTree 4 := .split 1 44 node580 node580

private def node666 : MidTree 4 := .split 1 44 node582 node582

private def node667 : MidTree 4 := .split 3 50 node665 node666

private def node668 : MidTree 4 := .split 2 34 node667 node257

private def node669 : MidTree 4 := .split 1 41 node619 node668

private def node670 : MidTree 4 := .split 2 39 node669 node257

private def node671 : MidTree 4 := .midState node670

private def node672 : MidTree 4 := .ask 30 ![.empty, .empty, .empty, node671]

private def node673 : MidTree 4 := .split 2 38 node306 node672

private def node674 : MidTree 4 := .split 1 39 node664 node673

private def node675 : MidTree 4 := .split 0 2 node645 node674

private def node676 : MidTree 4 := .split 3 36 node0 node675

private def node677 : MidTree 4 := .split 2 36 node572 node676

private def node678 : MidTree 4 := .split 0 4 node677 node1

private def node679 : MidTree 4 := .split 1 36 node641 node678

private def node680 : MidTree 4 := .split 2 37 node311 node425

private def node681 : MidTree 4 := .split 1 36 node680 node419

private def node682 : MidTree 4 := .split 2 49 node251 node251

private def node683 : MidTree 4 := .split 1 30 node682 node414

private def node684 : MidTree 4 := .split 1 36 node683 node414

private def node685 : MidTree 4 := .split 2 43 node681 node684

private def node686 : MidTree 4 := .midState node685

private def node687 : MidTree 4 := .ask 33 ![.empty, .empty, .empty, node686]

private def node688 : MidTree 4 := .split 2 39 node679 node687

private def node689 : MidTree 4 := .split 3 32 node21 node688

private def node690 : MidTree 4 := .split 0 8 node689 node214

private def node691 : MidTree 4 := .split 3 24 node21 node690

private def node692 : MidTree 4 := .midState node691

private def node693 : MidTree 4 := .split 2 42 node571 node692

private def node694 : MidTree 4 := .split 0 25 node148 node148

private def node695 : MidTree 4 := .split 0 25 node214 node214

private def node696 : MidTree 4 := .split 2 32 node694 node695

private def node697 : MidTree 4 := .split 3 24 node21 node696

private def node698 : MidTree 4 := .midState node697

private def node699 : MidTree 4 := .split 0 16 node693 node698

private def node700 : MidTree 4 := .split 2 28 node570 node699

private def node701 : MidTree 4 := .ask 28 ![.empty, .empty, .empty, .empty]

private def node702 : MidTree 4 := .split 0 41 node148 node148

private def node703 : MidTree 4 := .split 2 12 node702 node702

private def node704 : MidTree 4 := .split 3 24 node701 node703

private def node705 : MidTree 4 := .split 0 59 node148 node156

private def node706 : MidTree 4 := .split 2 12 node705 node705

private def node707 : MidTree 4 := .split 3 24 node0 node706

private def node708 : MidTree 4 := .split 0 50 node704 node707

private def node709 : MidTree 4 := .split 0 41 node214 node214

private def node710 : MidTree 4 := .split 2 34 node702 node709

private def node711 : MidTree 4 := .split 3 24 node21 node710

private def node712 : MidTree 4 := .split 0 59 node214 node156

private def node713 : MidTree 4 := .split 2 34 node705 node712

private def node714 : MidTree 4 := .split 3 24 node0 node713

private def node715 : MidTree 4 := .split 0 50 node711 node714

private def node716 : MidTree 4 := .split 2 23 node708 node715

private def node717 : MidTree 4 := .midState node716

private def node718 : MidTree 4 := .split 0 33 node700 node717

private def node719 : MidTree 4 := .ask 12 ![node568, .empty, node569, node718]

private def node720 : MidTree 4 := .endState node719

private def node721 : MidTree 4 := .ask 18 ![node567, node720, .empty, node14]

private def node722 : MidTree 4 := .endState node721

private def node723 : MidTree 4 := .ask 8 ![node4, node565, node722, .empty]

private def node724 : MidTree 4 := .endState node723

private def node725 : MidTree 4 := .ask 34 ![.empty, .empty, node561, node724]

private def expand (n : ℕ) (j : Fin 3) (b : CenteredBox 4) :=
  (metricExpand (lo (angle n) j) (hi (angle n) j) b).restrict (cap)

private abbrev checked (c : MidTree 4) (n : ℕ) (u : Option (ℕ × CenteredBox 4)) (b : CenteredBox 4) :=
  c.checkMoves 34 (expand 0 0) (fun j => expand j 1) (fun j => expand j 2) n u b = true

private theorem transfer {c n u u' b b'} (h : checked c n u b) (hu : u=u') (hb : b=b') :
    checked c n u' b' := by subst u'; subst b'; exact h

private theorem splitPiece {i p l r n u b} (hl : checked l n u (b.left i p))
    (hr : checked r n u (b.right i (p+1))) : checked (.split i p l r) n u b :=
  Bool.and_eq_true_iff.mpr ⟨hl,hr⟩

private theorem endPiece {j a c n b} (h : checked c n none b) :
    checked (.endState c) n (some (j,a)) b := h

private theorem midPiece {j a c n b} (h : checked c n none ((expand j 2 b).restrict a)) :
    checked (.midState c) n (some (j,a)) b := h

private theorem askPiece {j x ch n b} (hx : x ≤ 34)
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
private theorem piece0 : checked node8 8 (some (0,![(0,67),(1,67),(59,68),(0,68)])) ![(48,48),(1,67),(49,68),(0,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece1 : checked node0 5 none ![(0,7),(36,36),(1,34),(0,35)] := by decide

set_option maxHeartbeats 0 in
private theorem piece2 : checked node13 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(48,48),(0,67)] := by decide

set_option maxHeartbeats 0 in
private theorem piece3 : checked node19 4 none ![(0,4),(31,36),(25,31),(33,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece4 : checked node20 3 none ![(4,4),(19,47),(5,26),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece5 : checked node35 3 none ![(4,4),(19,33),(5,26),(23,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece6 : checked node46 3 none ![(4,4),(34,47),(5,26),(23,37)] := by decide

private theorem piece7 : checked node47 3 none ![(4,4),(19,47),(5,26),(23,37)] := splitPiece (transfer piece5 (by decide) (by decide)) (transfer piece6 (by decide) (by decide))

private theorem piece8 : checked node48 3 none ![(4,4),(19,47),(5,26),(7,37)] := splitPiece (transfer piece4 (by decide) (by decide)) (transfer piece7 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece9 : checked node0 3 none ![(4,4),(19,47),(27,47),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece10 : checked node61 3 none ![(4,4),(19,33),(27,47),(23,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece11 : checked node72 3 none ![(4,4),(34,47),(27,47),(23,37)] := by decide

private theorem piece12 : checked node73 3 none ![(4,4),(19,47),(27,47),(23,37)] := splitPiece (transfer piece10 (by decide) (by decide)) (transfer piece11 (by decide) (by decide))

private theorem piece13 : checked node74 3 none ![(4,4),(19,47),(27,47),(7,37)] := splitPiece (transfer piece9 (by decide) (by decide)) (transfer piece12 (by decide) (by decide))

private theorem piece14 : checked node75 3 none ![(4,4),(19,47),(5,47),(7,37)] := splitPiece (transfer piece8 (by decide) (by decide)) (transfer piece13 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece15 : checked node1 3 none ![(4,4),(19,47),(5,47),(38,68)] := by decide

private theorem piece16 : checked node76 3 none ![(4,4),(19,47),(5,47),(7,68)] := splitPiece (transfer piece14 (by decide) (by decide)) (transfer piece15 (by decide) (by decide))

private theorem piece17 : checked node77 3 (some (0,![(0,5),(25,41),(15,37),(23,57)])) ![(4,4),(19,47),(5,47),(7,68)] := endPiece (transfer piece16 (by decide) (by decide))

private theorem piece18 : checked node78 4 none ![(0,4),(31,36),(25,28),(38,42)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece17 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece19 : checked node84 4 none ![(0,4),(31,36),(29,31),(38,42)] := by decide

private theorem piece20 : checked node85 4 none ![(0,4),(31,36),(25,31),(38,42)] := splitPiece (transfer piece18 (by decide) (by decide)) (transfer piece19 (by decide) (by decide))

private theorem piece21 : checked node86 4 none ![(0,4),(31,36),(25,31),(33,42)] := splitPiece (transfer piece3 (by decide) (by decide)) (transfer piece20 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece22 : checked node1 4 none ![(5,9),(31,36),(25,31),(33,42)] := by decide

private theorem piece23 : checked node87 4 none ![(0,9),(31,36),(25,31),(33,42)] := splitPiece (transfer piece21 (by decide) (by decide)) (transfer piece22 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece24 : checked node19 4 none ![(0,4),(37,41),(25,31),(33,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece25 : checked node21 3 none ![(4,4),(25,53),(5,26),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece26 : checked node100 3 none ![(4,4),(25,39),(5,26),(23,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece27 : checked node111 3 none ![(4,4),(40,53),(5,26),(23,37)] := by decide

private theorem piece28 : checked node112 3 none ![(4,4),(25,53),(5,26),(23,37)] := splitPiece (transfer piece26 (by decide) (by decide)) (transfer piece27 (by decide) (by decide))

private theorem piece29 : checked node113 3 none ![(4,4),(25,53),(5,26),(7,37)] := splitPiece (transfer piece25 (by decide) (by decide)) (transfer piece28 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece30 : checked node0 3 none ![(4,4),(25,53),(27,47),(7,22)] := by decide

set_option maxHeartbeats 0 in
private theorem piece31 : checked node126 3 none ![(4,4),(25,39),(27,47),(23,37)] := by decide

set_option maxHeartbeats 0 in
private theorem piece32 : checked node137 3 none ![(4,4),(40,53),(27,47),(23,37)] := by decide

private theorem piece33 : checked node138 3 none ![(4,4),(25,53),(27,47),(23,37)] := splitPiece (transfer piece31 (by decide) (by decide)) (transfer piece32 (by decide) (by decide))

private theorem piece34 : checked node139 3 none ![(4,4),(25,53),(27,47),(7,37)] := splitPiece (transfer piece30 (by decide) (by decide)) (transfer piece33 (by decide) (by decide))

private theorem piece35 : checked node140 3 none ![(4,4),(25,53),(5,47),(7,37)] := splitPiece (transfer piece29 (by decide) (by decide)) (transfer piece34 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece36 : checked node1 3 none ![(4,4),(25,53),(5,47),(38,68)] := by decide

private theorem piece37 : checked node141 3 none ![(4,4),(25,53),(5,47),(7,68)] := splitPiece (transfer piece35 (by decide) (by decide)) (transfer piece36 (by decide) (by decide))

private theorem piece38 : checked node142 3 (some (0,![(0,5),(31,47),(15,37),(23,57)])) ![(4,4),(25,53),(5,47),(7,68)] := endPiece (transfer piece37 (by decide) (by decide))

private theorem piece39 : checked node143 4 none ![(0,4),(37,41),(25,28),(38,42)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece38 (by decide) (by decide)
  · trivial
  · trivial
  · trivial

set_option maxHeartbeats 0 in
private theorem piece40 : checked node84 4 none ![(0,4),(37,41),(29,31),(38,42)] := by decide

private theorem piece41 : checked node144 4 none ![(0,4),(37,41),(25,31),(38,42)] := splitPiece (transfer piece39 (by decide) (by decide)) (transfer piece40 (by decide) (by decide))

private theorem piece42 : checked node145 4 none ![(0,4),(37,41),(25,31),(33,42)] := splitPiece (transfer piece24 (by decide) (by decide)) (transfer piece41 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece43 : checked node1 4 none ![(5,9),(37,41),(25,31),(33,42)] := by decide

private theorem piece44 : checked node146 4 none ![(0,9),(37,41),(25,31),(33,42)] := splitPiece (transfer piece42 (by decide) (by decide)) (transfer piece43 (by decide) (by decide))

private theorem piece45 : checked node147 4 none ![(0,9),(31,41),(25,31),(33,42)] := splitPiece (transfer piece23 (by decide) (by decide)) (transfer piece44 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece46 : checked node168 4 none ![(0,9),(31,41),(32,37),(33,42)] := by decide

private theorem piece47 : checked node169 4 none ![(0,9),(31,41),(25,37),(33,42)] := splitPiece (transfer piece45 (by decide) (by decide)) (transfer piece46 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece48 : checked node190 4 none ![(0,4),(31,36),(25,31),(43,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece49 : checked node208 4 none ![(0,4),(31,36),(25,31),(48,51)] := by decide

private theorem piece50 : checked node209 4 none ![(0,4),(31,36),(25,31),(43,51)] := splitPiece (transfer piece48 (by decide) (by decide)) (transfer piece49 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece51 : checked node1 4 none ![(5,9),(31,36),(25,31),(43,51)] := by decide

private theorem piece52 : checked node210 4 none ![(0,9),(31,36),(25,31),(43,51)] := splitPiece (transfer piece50 (by decide) (by decide)) (transfer piece51 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece53 : checked node230 4 none ![(0,4),(37,41),(25,31),(43,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece54 : checked node247 4 none ![(0,4),(37,41),(25,31),(48,51)] := by decide

private theorem piece55 : checked node248 4 none ![(0,4),(37,41),(25,31),(43,51)] := splitPiece (transfer piece53 (by decide) (by decide)) (transfer piece54 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece56 : checked node1 4 none ![(5,9),(37,41),(25,31),(43,51)] := by decide

private theorem piece57 : checked node249 4 none ![(0,9),(37,41),(25,31),(43,51)] := splitPiece (transfer piece55 (by decide) (by decide)) (transfer piece56 (by decide) (by decide))

private theorem piece58 : checked node250 4 none ![(0,9),(31,41),(25,31),(43,51)] := splitPiece (transfer piece52 (by decide) (by decide)) (transfer piece57 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece59 : checked node252 4 none ![(0,9),(31,41),(32,37),(43,51)] := by decide

private theorem piece60 : checked node253 4 none ![(0,9),(31,41),(25,37),(43,51)] := splitPiece (transfer piece58 (by decide) (by decide)) (transfer piece59 (by decide) (by decide))

private theorem piece61 : checked node254 4 none ![(0,9),(31,41),(25,37),(33,51)] := splitPiece (transfer piece47 (by decide) (by decide)) (transfer piece60 (by decide) (by decide))

private theorem piece62 : checked node255 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(15,28),(48,48)] := midPiece (transfer piece61 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece63 : checked node280 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(29,41),(48,48)] := by decide

private theorem piece64 : checked node281 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(15,41),(48,48)] := splitPiece (transfer piece62 (by decide) (by decide)) (transfer piece63 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece65 : checked node287 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(42,68),(48,48)] := by decide

private theorem piece66 : checked node288 4 (some (0,![(0,9),(31,41),(25,68),(0,51)])) ![(0,11),(25,47),(15,68),(48,48)] := splitPiece (transfer piece64 (by decide) (by decide)) (transfer piece65 (by decide) (by decide))

private theorem piece67 : checked node289 5 none ![(0,7),(36,36),(35,68),(0,35)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece2 (by decide) (by decide)
  · exact transfer piece66 (by decide) (by decide)

private theorem piece68 : checked node290 5 none ![(0,7),(36,36),(1,68),(0,35)] := splitPiece (transfer piece1 (by decide) (by decide)) (transfer piece67 (by decide) (by decide))

private theorem piece69 : checked node291 5 (some (0,![(0,5),(19,67),(1,68),(0,19)])) ![(0,7),(36,36),(1,68),(0,35)] := endPiece (transfer piece68 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece70 : checked node14 5 (some (0,![(0,5),(19,67),(1,68),(0,19)])) ![(0,7),(13,67),(36,36),(0,35)] := by decide

private theorem piece71 : checked node292 6 none ![(0,3),(25,67),(9,68),(4,4)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece69 (by decide) (by decide)
  · exact transfer piece70 (by decide) (by decide)
  · trivial

private theorem piece72 : checked node293 6 (some (0,![(0,1),(31,65),(19,68),(0,68)])) ![(0,3),(25,67),(9,68),(4,4)] := endPiece (transfer piece71 (by decide) (by decide))

private theorem piece73 : checked node294 7 none ![(0,0),(37,59),(29,68),(0,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece72 (by decide) (by decide)

private theorem piece74 : checked node295 7 (some (0,![(0,67),(43,53),(39,68),(0,68)])) ![(0,0),(37,59),(29,68),(0,68)] := endPiece (transfer piece73 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece75 : checked node302 6 (some (0,![(0,67),(31,65),(19,68),(0,15)])) ![(36,36),(25,67),(9,68),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece76 : checked node79 6 none ![(0,33),(36,36),(9,38),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece77 : checked node13 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,37),(25,47),(48,48),(0,63)] := by decide

set_option maxHeartbeats 0 in
private theorem piece78 : checked node305 5 none ![(0,9),(31,41),(29,35),(33,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece79 : checked node0 5 none ![(0,4),(31,36),(36,41),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece80 : checked node306 5 none ![(0,4),(31,33),(36,38),(37,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece81 : checked node325 4 none ![(0,5),(25,32),(29,40),(47,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece82 : checked node341 4 none ![(0,5),(33,39),(29,40),(47,55)] := by decide

private theorem piece83 : checked node342 4 none ![(0,5),(25,39),(29,40),(47,55)] := splitPiece (transfer piece81 (by decide) (by decide)) (transfer piece82 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece84 : checked node257 4 none ![(0,5),(25,39),(41,51),(47,55)] := by decide

private theorem piece85 : checked node343 4 none ![(0,5),(25,39),(29,51),(47,55)] := splitPiece (transfer piece83 (by decide) (by decide)) (transfer piece84 (by decide) (by decide))

private theorem piece86 : checked node344 4 (some (0,![(0,5),(25,39),(29,51),(21,55)])) ![(0,7),(19,45),(19,61),(62,62)] := midPiece (transfer piece85 (by decide) (by decide))

private theorem piece87 : checked node345 5 none ![(0,4),(31,33),(39,41),(37,40)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece86 (by decide) (by decide)

private theorem piece88 : checked node346 5 none ![(0,4),(31,33),(36,41),(37,40)] := splitPiece (transfer piece80 (by decide) (by decide)) (transfer piece87 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece89 : checked node306 5 none ![(0,4),(34,36),(36,38),(37,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece90 : checked node350 4 none ![(0,5),(29,35),(29,40),(47,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece91 : checked node356 4 none ![(0,5),(36,41),(29,40),(47,55)] := by decide

private theorem piece92 : checked node357 4 none ![(0,5),(29,41),(29,40),(47,55)] := splitPiece (transfer piece90 (by decide) (by decide)) (transfer piece91 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece93 : checked node257 4 none ![(0,5),(29,41),(41,51),(47,55)] := by decide

private theorem piece94 : checked node358 4 none ![(0,5),(29,41),(29,51),(47,55)] := splitPiece (transfer piece92 (by decide) (by decide)) (transfer piece93 (by decide) (by decide))

private theorem piece95 : checked node359 4 (some (0,![(0,5),(29,41),(29,51),(21,55)])) ![(0,7),(23,47),(19,61),(62,62)] := midPiece (transfer piece94 (by decide) (by decide))

private theorem piece96 : checked node360 5 none ![(0,4),(34,36),(39,41),(37,40)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece95 (by decide) (by decide)

private theorem piece97 : checked node361 5 none ![(0,4),(34,36),(36,41),(37,40)] := splitPiece (transfer piece89 (by decide) (by decide)) (transfer piece96 (by decide) (by decide))

private theorem piece98 : checked node362 5 none ![(0,4),(31,36),(36,41),(37,40)] := splitPiece (transfer piece88 (by decide) (by decide)) (transfer piece97 (by decide) (by decide))

private theorem piece99 : checked node363 5 none ![(0,4),(31,36),(36,41),(33,40)] := splitPiece (transfer piece79 (by decide) (by decide)) (transfer piece98 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece100 : checked node1 5 none ![(5,9),(31,36),(36,41),(33,40)] := by decide

private theorem piece101 : checked node364 5 none ![(0,9),(31,36),(36,41),(33,40)] := splitPiece (transfer piece99 (by decide) (by decide)) (transfer piece100 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece102 : checked node0 5 none ![(0,4),(37,41),(36,41),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece103 : checked node306 5 none ![(0,4),(37,41),(36,38),(37,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece104 : checked node381 4 none ![(0,5),(31,39),(29,40),(47,55)] := by decide

set_option maxHeartbeats 0 in
private theorem piece105 : checked node399 4 none ![(0,5),(40,47),(29,40),(47,55)] := by decide

private theorem piece106 : checked node400 4 none ![(0,5),(31,47),(29,40),(47,55)] := splitPiece (transfer piece104 (by decide) (by decide)) (transfer piece105 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece107 : checked node257 4 none ![(0,5),(31,47),(41,51),(47,55)] := by decide

private theorem piece108 : checked node401 4 none ![(0,5),(31,47),(29,51),(47,55)] := splitPiece (transfer piece106 (by decide) (by decide)) (transfer piece107 (by decide) (by decide))

private theorem piece109 : checked node402 4 (some (0,![(0,5),(31,47),(29,51),(21,55)])) ![(0,7),(25,53),(19,61),(62,62)] := midPiece (transfer piece108 (by decide) (by decide))

private theorem piece110 : checked node403 5 none ![(0,4),(37,41),(39,41),(37,40)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece109 (by decide) (by decide)

private theorem piece111 : checked node404 5 none ![(0,4),(37,41),(36,41),(37,40)] := splitPiece (transfer piece103 (by decide) (by decide)) (transfer piece110 (by decide) (by decide))

private theorem piece112 : checked node405 5 none ![(0,4),(37,41),(36,41),(33,40)] := splitPiece (transfer piece102 (by decide) (by decide)) (transfer piece111 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece113 : checked node1 5 none ![(5,9),(37,41),(36,41),(33,40)] := by decide

private theorem piece114 : checked node406 5 none ![(0,9),(37,41),(36,41),(33,40)] := splitPiece (transfer piece112 (by decide) (by decide)) (transfer piece113 (by decide) (by decide))

private theorem piece115 : checked node407 5 none ![(0,9),(31,41),(36,41),(33,40)] := splitPiece (transfer piece101 (by decide) (by decide)) (transfer piece114 (by decide) (by decide))

private theorem piece116 : checked node408 5 none ![(0,9),(31,41),(29,41),(33,40)] := splitPiece (transfer piece78 (by decide) (by decide)) (transfer piece115 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece117 : checked node409 5 none ![(0,9),(31,41),(29,41),(41,47)] := by decide

private theorem piece118 : checked node410 5 none ![(0,9),(31,41),(29,41),(33,47)] := splitPiece (transfer piece116 (by decide) (by decide)) (transfer piece117 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece119 : checked node1 5 none ![(10,19),(31,41),(29,41),(33,47)] := by decide

private theorem piece120 : checked node411 5 none ![(0,19),(31,41),(29,41),(33,47)] := splitPiece (transfer piece118 (by decide) (by decide)) (transfer piece119 (by decide) (by decide))

private theorem piece121 : checked node412 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,18),(25,47),(19,31),(48,48)] := midPiece (transfer piece120 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece122 : checked node422 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,18),(25,47),(32,43),(48,48)] := by decide

private theorem piece123 : checked node423 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,18),(25,47),(19,43),(48,48)] := splitPiece (transfer piece121 (by decide) (by decide)) (transfer piece122 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece124 : checked node4 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(19,37),(25,47),(19,43),(48,48)] := by decide

private theorem piece125 : checked node424 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,37),(25,47),(19,43),(48,48)] := splitPiece (transfer piece123 (by decide) (by decide)) (transfer piece124 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece126 : checked node436 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,37),(25,47),(44,68),(48,48)] := by decide

private theorem piece127 : checked node437 5 (some (0,![(0,35),(31,41),(29,68),(0,47)])) ![(0,37),(25,47),(19,68),(48,48)] := splitPiece (transfer piece125 (by decide) (by decide)) (transfer piece126 (by decide) (by decide))

private theorem piece128 : checked node438 6 none ![(0,33),(36,36),(39,68),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece77 (by decide) (by decide)
  · exact transfer piece127 (by decide) (by decide)

private theorem piece129 : checked node439 6 none ![(0,33),(36,36),(9,68),(0,31)] := splitPiece (transfer piece76 (by decide) (by decide)) (transfer piece128 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece130 : checked node440 6 none ![(34,67),(36,36),(9,68),(0,31)] := by decide

private theorem piece131 : checked node441 6 none ![(0,67),(36,36),(9,68),(0,31)] := splitPiece (transfer piece129 (by decide) (by decide)) (transfer piece130 (by decide) (by decide))

private theorem piece132 : checked node442 6 (some (0,![(0,67),(31,65),(19,68),(0,15)])) ![(0,67),(36,36),(9,68),(0,31)] := endPiece (transfer piece131 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece133 : checked node14 6 (some (0,![(0,67),(31,65),(19,68),(0,15)])) ![(0,67),(25,67),(36,36),(0,31)] := by decide

private theorem piece134 : checked node443 7 none ![(0,67),(37,59),(29,68),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece75 (by decide) (by decide)
  · exact transfer piece132 (by decide) (by decide)
  · exact transfer piece133 (by decide) (by decide)
  · trivial

private theorem piece135 : checked node444 7 (some (0,![(0,67),(43,53),(39,68),(0,68)])) ![(0,67),(37,59),(29,68),(0,0)] := endPiece (transfer piece134 (by decide) (by decide))

private theorem piece136 : checked node445 8 none ![(0,67),(48,48),(49,68),(0,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece74 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece135 (by decide) (by decide)

private theorem piece137 : checked node446 8 (some (0,![(0,67),(1,67),(59,68),(0,68)])) ![(0,67),(48,48),(49,68),(0,68)] := endPiece (transfer piece136 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece138 : checked node9 7 (some (0,![(0,67),(1,67),(39,68),(33,63)])) ![(16,16),(1,67),(29,68),(17,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece139 : checked node79 4 none ![(0,11),(36,36),(1,34),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece140 : checked node13 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(48,48),(0,63)] := by decide

set_option maxHeartbeats 0 in
private theorem piece141 : checked node455 3 none ![(0,13),(31,41),(25,37),(33,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece142 : checked node471 3 none ![(0,6),(31,36),(25,31),(41,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece143 : checked node488 3 none ![(0,6),(37,41),(25,31),(41,47)] := by decide

private theorem piece144 : checked node489 3 none ![(0,6),(31,41),(25,31),(41,47)] := splitPiece (transfer piece142 (by decide) (by decide)) (transfer piece143 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece145 : checked node491 3 none ![(0,6),(31,41),(32,37),(41,47)] := by decide

private theorem piece146 : checked node492 3 none ![(0,6),(31,41),(25,37),(41,47)] := splitPiece (transfer piece144 (by decide) (by decide)) (transfer piece145 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece147 : checked node1 3 none ![(7,13),(31,41),(25,37),(41,47)] := by decide

private theorem piece148 : checked node493 3 none ![(0,13),(31,41),(25,37),(41,47)] := splitPiece (transfer piece146 (by decide) (by decide)) (transfer piece147 (by decide) (by decide))

private theorem piece149 : checked node494 3 none ![(0,13),(31,41),(25,37),(33,47)] := splitPiece (transfer piece141 (by decide) (by decide)) (transfer piece148 (by decide) (by decide))

private theorem piece150 : checked node495 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,28),(48,48)] := midPiece (transfer piece149 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece151 : checked node504 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(29,41),(48,48)] := by decide

private theorem piece152 : checked node505 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,41),(48,48)] := splitPiece (transfer piece150 (by decide) (by decide)) (transfer piece151 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece153 : checked node509 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(42,68),(48,48)] := by decide

private theorem piece154 : checked node510 3 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,68),(48,48)] := splitPiece (transfer piece152 (by decide) (by decide)) (transfer piece153 (by decide) (by decide))

private theorem piece155 : checked node511 4 none ![(0,11),(36,36),(35,68),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece140 (by decide) (by decide)
  · exact transfer piece154 (by decide) (by decide)

private theorem piece156 : checked node512 4 none ![(0,11),(36,36),(1,68),(0,31)] := splitPiece (transfer piece139 (by decide) (by decide)) (transfer piece155 (by decide) (by decide))

private theorem piece157 : checked node513 4 (some (0,![(0,9),(1,45),(1,68),(0,15)])) ![(0,11),(36,36),(1,68),(0,31)] := endPiece (transfer piece156 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece158 : checked node514 4 (some (0,![(0,9),(1,45),(1,68),(0,15)])) ![(0,11),(1,51),(36,36),(0,31)] := by decide

private theorem piece159 : checked node515 5 none ![(1,7),(1,39),(1,68),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece157 (by decide) (by decide)
  · exact transfer piece158 (by decide) (by decide)
  · trivial

private theorem piece160 : checked node516 5 (some (0,![(3,5),(1,33),(1,68),(0,68)])) ![(1,7),(1,39),(1,68),(0,0)] := endPiece (transfer piece159 (by decide) (by decide))

private theorem piece161 : checked node517 6 none ![(4,4),(5,27),(9,68),(0,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece160 (by decide) (by decide)

private theorem piece162 : checked node518 6 (some (0,![(0,67),(11,21),(19,68),(1,68)])) ![(4,4),(5,27),(9,68),(0,68)] := endPiece (transfer piece161 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece163 : checked node519 6 none ![(0,33),(5,27),(9,68),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece164 : checked node0 6 none ![(34,67),(5,27),(9,38),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece165 : checked node532 6 none ![(34,50),(5,27),(39,53),(4,4)] := by decide

set_option maxHeartbeats 0 in
private theorem piece166 : checked node550 6 none ![(34,50),(5,27),(54,68),(4,4)] := by decide

private theorem piece167 : checked node551 6 none ![(34,50),(5,27),(39,68),(4,4)] := splitPiece (transfer piece165 (by decide) (by decide)) (transfer piece166 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece168 : checked node519 6 none ![(51,67),(5,27),(39,68),(4,4)] := by decide

private theorem piece169 : checked node552 6 none ![(34,67),(5,27),(39,68),(4,4)] := splitPiece (transfer piece167 (by decide) (by decide)) (transfer piece168 (by decide) (by decide))

private theorem piece170 : checked node553 6 none ![(34,67),(5,27),(9,68),(4,4)] := splitPiece (transfer piece164 (by decide) (by decide)) (transfer piece169 (by decide) (by decide))

private theorem piece171 : checked node554 6 none ![(0,67),(5,27),(9,68),(4,4)] := splitPiece (transfer piece163 (by decide) (by decide)) (transfer piece170 (by decide) (by decide))

private theorem piece172 : checked node555 6 (some (0,![(0,67),(11,21),(19,68),(1,68)])) ![(0,67),(5,27),(9,68),(4,4)] := endPiece (transfer piece171 (by decide) (by decide))

private theorem piece173 : checked node556 7 none ![(0,67),(16,16),(29,68),(17,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece162 (by decide) (by decide)
  · trivial
  · trivial
  · exact transfer piece172 (by decide) (by decide)

private theorem piece174 : checked node557 7 (some (0,![(0,67),(1,67),(39,68),(33,63)])) ![(0,67),(16,16),(29,68),(17,68)] := endPiece (transfer piece173 (by decide) (by decide))

private theorem piece175 : checked node558 8 none ![(0,67),(1,67),(49,68),(48,48)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece138 (by decide) (by decide)
  · exact transfer piece174 (by decide) (by decide)
  · trivial
  · trivial

private theorem piece176 : checked node559 8 (some (0,![(0,67),(1,67),(59,68),(0,68)])) ![(0,67),(1,67),(49,68),(48,48)] := endPiece (transfer piece175 (by decide) (by decide))

private theorem piece177 : checked node560 9 none ![(0,67),(1,67),(68,68),(0,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece0 (by decide) (by decide)
  · exact transfer piece137 (by decide) (by decide)
  · trivial
  · exact transfer piece176 (by decide) (by decide)

private theorem piece178 : checked node561 9 (some (0,![(0,67),(1,67),(1,68),(0,68)])) ![(0,67),(1,67),(68,68),(0,68)] := endPiece (transfer piece177 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece179 : checked node4 8 (some (0,![(0,67),(1,67),(1,68),(53,68)])) ![(16,16),(1,67),(1,68),(37,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece180 : checked node79 5 none ![(0,11),(36,36),(1,34),(0,31)] := by decide

set_option maxHeartbeats 0 in
private theorem piece181 : checked node13 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(48,48),(0,63)] := by decide

set_option maxHeartbeats 0 in
private theorem piece182 : checked node455 4 none ![(0,13),(31,41),(25,37),(33,40)] := by decide

set_option maxHeartbeats 0 in
private theorem piece183 : checked node471 4 none ![(0,6),(31,36),(25,31),(41,47)] := by decide

set_option maxHeartbeats 0 in
private theorem piece184 : checked node488 4 none ![(0,6),(37,41),(25,31),(41,47)] := by decide

private theorem piece185 : checked node489 4 none ![(0,6),(31,41),(25,31),(41,47)] := splitPiece (transfer piece183 (by decide) (by decide)) (transfer piece184 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece186 : checked node491 4 none ![(0,6),(31,41),(32,37),(41,47)] := by decide

private theorem piece187 : checked node492 4 none ![(0,6),(31,41),(25,37),(41,47)] := splitPiece (transfer piece185 (by decide) (by decide)) (transfer piece186 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece188 : checked node1 4 none ![(7,13),(31,41),(25,37),(41,47)] := by decide

private theorem piece189 : checked node493 4 none ![(0,13),(31,41),(25,37),(41,47)] := splitPiece (transfer piece187 (by decide) (by decide)) (transfer piece188 (by decide) (by decide))

private theorem piece190 : checked node494 4 none ![(0,13),(31,41),(25,37),(33,47)] := splitPiece (transfer piece182 (by decide) (by decide)) (transfer piece189 (by decide) (by decide))

private theorem piece191 : checked node495 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,28),(48,48)] := midPiece (transfer piece190 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece192 : checked node504 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(29,41),(48,48)] := by decide

private theorem piece193 : checked node505 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,41),(48,48)] := splitPiece (transfer piece191 (by decide) (by decide)) (transfer piece192 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece194 : checked node509 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(42,68),(48,48)] := by decide

private theorem piece195 : checked node510 4 (some (0,![(0,13),(31,41),(25,68),(0,47)])) ![(0,15),(25,47),(15,68),(48,48)] := splitPiece (transfer piece193 (by decide) (by decide)) (transfer piece194 (by decide) (by decide))

private theorem piece196 : checked node511 5 none ![(0,11),(36,36),(35,68),(0,31)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece181 (by decide) (by decide)
  · exact transfer piece195 (by decide) (by decide)

private theorem piece197 : checked node512 5 none ![(0,11),(36,36),(1,68),(0,31)] := splitPiece (transfer piece180 (by decide) (by decide)) (transfer piece196 (by decide) (by decide))

private theorem piece198 : checked node513 5 (some (0,![(0,9),(1,45),(1,68),(0,15)])) ![(0,11),(36,36),(1,68),(0,31)] := endPiece (transfer piece197 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece199 : checked node514 5 (some (0,![(0,9),(1,45),(1,68),(0,15)])) ![(0,11),(1,51),(36,36),(0,31)] := by decide

private theorem piece200 : checked node515 6 none ![(1,7),(1,39),(1,68),(0,0)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · exact transfer piece198 (by decide) (by decide)
  · exact transfer piece199 (by decide) (by decide)
  · trivial

private theorem piece201 : checked node516 6 (some (0,![(3,5),(1,33),(1,68),(0,68)])) ![(1,7),(1,39),(1,68),(0,0)] := endPiece (transfer piece200 (by decide) (by decide))

private theorem piece202 : checked node517 7 none ![(4,4),(5,27),(1,68),(5,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · trivial
  · exact transfer piece201 (by decide) (by decide)

private theorem piece203 : checked node518 7 (some (0,![(0,67),(11,21),(1,68),(21,68)])) ![(4,4),(5,27),(1,68),(5,68)] := endPiece (transfer piece202 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece204 : checked node563 7 (some (0,![(0,67),(11,21),(1,68),(21,68)])) ![(0,67),(5,27),(4,4),(5,68)] := by decide

private theorem piece205 : checked node564 8 none ![(0,67),(16,16),(1,68),(37,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece203 (by decide) (by decide)
  · trivial
  · exact transfer piece204 (by decide) (by decide)
  · trivial

private theorem piece206 : checked node565 8 (some (0,![(0,67),(1,67),(1,68),(53,68)])) ![(0,67),(16,16),(1,68),(37,68)] := endPiece (transfer piece205 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece207 : checked node567 7 (some (0,![(0,67),(1,67),(7,25),(21,68)])) ![(36,36),(1,67),(1,35),(5,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece208 : checked node568 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(24,24),(25,47),(1,55),(0,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece209 : checked node569 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,67),(25,47),(24,24),(0,68)] := by decide

set_option maxHeartbeats 0 in
private theorem piece210 : checked node570 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,33),(25,47),(1,28),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece211 : checked node571 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,16),(25,47),(29,42),(24,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece212 : checked node21 6 none ![(0,17),(31,41),(33,45),(9,24)] := by decide

set_option maxHeartbeats 0 in
private theorem piece213 : checked node21 6 none ![(0,8),(31,41),(33,45),(25,32)] := by decide

set_option maxHeartbeats 0 in
private theorem piece214 : checked node572 6 none ![(0,4),(31,36),(33,36),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece215 : checked node0 6 none ![(0,4),(31,36),(37,39),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece216 : checked node578 6 none ![(0,2),(31,33),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece217 : checked node594 6 none ![(3,4),(31,32),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece218 : checked node607 6 none ![(3,4),(33,33),(37,39),(37,39)] := by decide

private theorem piece219 : checked node608 6 none ![(3,4),(31,33),(37,39),(37,39)] := splitPiece (transfer piece217 (by decide) (by decide)) (transfer piece218 (by decide) (by decide))

private theorem piece220 : checked node609 6 none ![(0,4),(31,33),(37,39),(37,39)] := splitPiece (transfer piece216 (by decide) (by decide)) (transfer piece219 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece221 : checked node611 6 none ![(0,2),(34,36),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece222 : checked node624 6 none ![(3,4),(34,35),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece223 : checked node635 6 none ![(3,4),(36,36),(37,39),(37,39)] := by decide

private theorem piece224 : checked node636 6 none ![(3,4),(34,36),(37,39),(37,39)] := splitPiece (transfer piece222 (by decide) (by decide)) (transfer piece223 (by decide) (by decide))

private theorem piece225 : checked node637 6 none ![(0,4),(34,36),(37,39),(37,39)] := splitPiece (transfer piece221 (by decide) (by decide)) (transfer piece224 (by decide) (by decide))

private theorem piece226 : checked node638 6 none ![(0,4),(31,36),(37,39),(37,39)] := splitPiece (transfer piece220 (by decide) (by decide)) (transfer piece225 (by decide) (by decide))

private theorem piece227 : checked node639 6 none ![(0,4),(31,36),(37,39),(33,39)] := splitPiece (transfer piece215 (by decide) (by decide)) (transfer piece226 (by decide) (by decide))

private theorem piece228 : checked node640 6 none ![(0,4),(31,36),(33,39),(33,39)] := splitPiece (transfer piece214 (by decide) (by decide)) (transfer piece227 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece229 : checked node1 6 none ![(5,8),(31,36),(33,39),(33,39)] := by decide

private theorem piece230 : checked node641 6 none ![(0,8),(31,36),(33,39),(33,39)] := splitPiece (transfer piece228 (by decide) (by decide)) (transfer piece229 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece231 : checked node572 6 none ![(0,4),(37,41),(33,36),(33,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece232 : checked node0 6 none ![(0,4),(37,41),(37,39),(33,36)] := by decide

set_option maxHeartbeats 0 in
private theorem piece233 : checked node645 6 none ![(0,2),(37,41),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece234 : checked node654 6 none ![(3,4),(37,38),(37,39),(37,39)] := by decide

set_option maxHeartbeats 0 in
private theorem piece235 : checked node663 6 none ![(3,4),(39,39),(37,39),(37,39)] := by decide

private theorem piece236 : checked node664 6 none ![(3,4),(37,39),(37,39),(37,39)] := splitPiece (transfer piece234 (by decide) (by decide)) (transfer piece235 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece237 : checked node673 6 none ![(3,4),(40,41),(37,39),(37,39)] := by decide

private theorem piece238 : checked node674 6 none ![(3,4),(37,41),(37,39),(37,39)] := splitPiece (transfer piece236 (by decide) (by decide)) (transfer piece237 (by decide) (by decide))

private theorem piece239 : checked node675 6 none ![(0,4),(37,41),(37,39),(37,39)] := splitPiece (transfer piece233 (by decide) (by decide)) (transfer piece238 (by decide) (by decide))

private theorem piece240 : checked node676 6 none ![(0,4),(37,41),(37,39),(33,39)] := splitPiece (transfer piece232 (by decide) (by decide)) (transfer piece239 (by decide) (by decide))

private theorem piece241 : checked node677 6 none ![(0,4),(37,41),(33,39),(33,39)] := splitPiece (transfer piece231 (by decide) (by decide)) (transfer piece240 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece242 : checked node1 6 none ![(5,8),(37,41),(33,39),(33,39)] := by decide

private theorem piece243 : checked node678 6 none ![(0,8),(37,41),(33,39),(33,39)] := splitPiece (transfer piece241 (by decide) (by decide)) (transfer piece242 (by decide) (by decide))

private theorem piece244 : checked node679 6 none ![(0,8),(31,41),(33,39),(33,39)] := splitPiece (transfer piece230 (by decide) (by decide)) (transfer piece243 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece245 : checked node687 6 none ![(0,8),(31,41),(40,45),(33,39)] := by decide

private theorem piece246 : checked node688 6 none ![(0,8),(31,41),(33,45),(33,39)] := splitPiece (transfer piece244 (by decide) (by decide)) (transfer piece245 (by decide) (by decide))

private theorem piece247 : checked node689 6 none ![(0,8),(31,41),(33,45),(25,39)] := splitPiece (transfer piece213 (by decide) (by decide)) (transfer piece246 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece248 : checked node214 6 none ![(9,17),(31,41),(33,45),(25,39)] := by decide

private theorem piece249 : checked node690 6 none ![(0,17),(31,41),(33,45),(25,39)] := splitPiece (transfer piece247 (by decide) (by decide)) (transfer piece248 (by decide) (by decide))

private theorem piece250 : checked node691 6 none ![(0,17),(31,41),(33,45),(9,39)] := splitPiece (transfer piece212 (by decide) (by decide)) (transfer piece249 (by decide) (by decide))

private theorem piece251 : checked node692 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,16),(25,47),(43,55),(24,24)] := midPiece (transfer piece250 (by decide) (by decide))

private theorem piece252 : checked node693 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,16),(25,47),(29,55),(24,24)] := splitPiece (transfer piece211 (by decide) (by decide)) (transfer piece251 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece253 : checked node698 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(17,33),(25,47),(29,55),(24,24)] := by decide

private theorem piece254 : checked node699 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,33),(25,47),(29,55),(24,24)] := splitPiece (transfer piece252 (by decide) (by decide)) (transfer piece253 (by decide) (by decide))

private theorem piece255 : checked node700 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,33),(25,47),(1,55),(24,24)] := splitPiece (transfer piece210 (by decide) (by decide)) (transfer piece254 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece256 : checked node717 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(34,67),(25,47),(1,55),(24,24)] := by decide

private theorem piece257 : checked node718 6 (some (0,![(0,67),(31,41),(1,45),(0,68)])) ![(0,67),(25,47),(1,55),(24,24)] := splitPiece (transfer piece255 (by decide) (by decide)) (transfer piece256 (by decide) (by decide))

private theorem piece258 : checked node719 7 none ![(0,67),(36,36),(1,35),(5,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece208 (by decide) (by decide)
  · trivial
  · exact transfer piece209 (by decide) (by decide)
  · exact transfer piece257 (by decide) (by decide)

private theorem piece259 : checked node720 7 (some (0,![(0,67),(1,67),(7,25),(21,68)])) ![(0,67),(36,36),(1,35),(5,68)] := endPiece (transfer piece258 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem piece260 : checked node14 7 (some (0,![(0,67),(1,67),(7,25),(21,68)])) ![(0,67),(1,67),(1,35),(36,36)] := by decide

private theorem piece261 : checked node721 8 none ![(0,67),(1,67),(16,16),(37,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece207 (by decide) (by decide)
  · exact transfer piece259 (by decide) (by decide)
  · trivial
  · exact transfer piece260 (by decide) (by decide)

private theorem piece262 : checked node722 8 (some (0,![(0,67),(1,67),(1,68),(53,68)])) ![(0,67),(1,67),(16,16),(37,68)] := endPiece (transfer piece261 (by decide) (by decide))

private theorem piece263 : checked node723 9 none ![(0,67),(1,67),(1,68),(68,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · exact transfer piece179 (by decide) (by decide)
  · exact transfer piece206 (by decide) (by decide)
  · exact transfer piece262 (by decide) (by decide)
  · trivial

private theorem piece264 : checked node724 9 (some (0,![(0,67),(1,67),(1,68),(0,68)])) ![(0,67),(1,67),(1,68),(68,68)] := endPiece (transfer piece263 (by decide) (by decide))

private theorem piece265 : checked node725 10 none ![(0,67),(1,67),(1,68),(0,68)] := by
  apply askPiece (by decide)
  intro i; fin_cases i
  · trivial
  · trivial
  · exact transfer piece178 (by decide) (by decide)
  · exact transfer piece264 (by decide) (by decide)

private theorem dead : checked node725 10 none (cap) := transfer piece265 rfl (by decide)

set_option maxHeartbeats 0 in
private theorem ordered : ∀ r : Fin 1, Monotone (pos r) := by
  exact (by decide : ∀ (r : Fin 1) (i j : Fin 35), i ≤ j → pos r i ≤ pos r j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem loTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 34),
    0 < lo g j i c → pos r (MetricCell.clip 34 (lo g j i c-1)).upper+cost g j r i ≤ pos r c.lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem hiTest : ∀ (g : Fin 1) (j : Fin 3) (i : Fin 4) (r : Fin 1) (c : MetricCell 34),
    hi g j i c < 68 → pos r c.upper+cost g j r i ≤ pos r (MetricCell.clip 34 (hi g j i c+1)).lower := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bound {v : Fin 4 → ℝ} {L : ℝ} (w : EndpointWitness v L 0 2)
    (t : ℝ) (nn : 0 ≤ t) (posV : ∀ i, 0 < v i)
    (pay : ∀ i, v i ≤ t*(![2,6,10,16] : Fin 4 → ℝ) i) : 2*L ≤ 34*t := by
  obtain ⟨S,N,h,vs,rfl,n0,left,right⟩ := w
  let T := S.shift N
  have budget (i) := pay i
  have bound := anchored_metric_bound_within (by decide : 0<34) pos (by decide) (by decide)
    angle theta (by intro g; fin_cases g <;> norm_num [theta])
    (by intro g; fin_cases g <;> norm_num [theta]) cost lo hi
    (fun g j i c v inside r => metric_lower_cutoff _ (ordered r) _ _ (loTest g j i r) c v inside)
    (fun g j i c v inside r => metric_upper_cutoff _ (ordered r) _ _ (hiTest g j i r) c v inside) cap (by decide) node725 10 dead T (h.shift n0)
    (fun _ => t) (fun _ => nn) (fun i => by change 0<S.v i; rw [vs]; exact posV i) ?_ ?_ ?_
  · have len : T.L=S.L := rfl
    rw [len] at bound; simpa [Fin.sum_univ_one,pos,mul_comm] using bound
  · intro g j i; change ![1,theta g,1-theta g] j*S.v i≤_
    rw [vs,Fin.sum_univ_one]; have key := budget i
    fin_cases g <;> fin_cases j <;> fin_cases i <;>
      norm_num [theta,cost,cost0,cost1] at key ⊢ <;> linarith only [key]
  · intro i z late hit
    rcases left i (z+N) (by linarith) hit with rfl | rfl <;> decide
  · intro i z late hit
    rcases right i (z+N) (by linarith) hit with rfl | rfl <;> decide

theorem alternatives {a b c d L : ℝ} (w : EndpointWitness ![a,b,c,d] L 0 2)
    (U : ℝ) (gain : U<L) (ap : 0<a) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    U<(17/2:ℝ)*a ∨ U<(17/6:ℝ)*b ∨ U<(17/10:ℝ)*c ∨ U<(17/16:ℝ)*d := by
  by_contra! no; obtain ⟨p,q,r,s⟩ := no
  have t := bound w (2*U/34) (by linarith) (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> norm_num <;> linarith)
  linarith only [gain,t]

end CrossMetric34

end Patrolling
