import Bound.MidpointCertificate

namespace Patrolling.Midpoint479

private def node0 : MidTree 3 := .ask 20 ![.empty, .empty, .empty]

private def node1 : MidTree 3 := .ask 0 ![.empty, .empty, .empty]

private def node2 : MidTree 3 := .split 2 20 node0 node1

private def node3 : MidTree 3 := .midState node2

private def node4 : MidTree 3 := .endState node0

private def node5 : MidTree 3 := .ask 19 ![.empty, .empty, .empty]

private def node6 : MidTree 3 := .endState node5

private def node7 : MidTree 3 := .split 2 18 node5 node1

private def node8 : MidTree 3 := .midState node7

private def node9 : MidTree 3 := .endState node1

private def node10 : MidTree 3 := .split 1 16 node8 node9

private def node11 : MidTree 3 := .split 0 30 node6 node10

private def node12 : MidTree 3 := .split 1 19 node11 node9

private def node13 : MidTree 3 := .split 0 26 node4 node12

private def node14 : MidTree 3 := .split 1 26 node13 node9

private def node15 : MidTree 3 := .ask 9 ![.empty, node3, node14]

private def node16 : MidTree 3 := .endState node15

private def node17 : MidTree 3 := .ask 11 ![.empty, .empty, node4]

private def node18 : MidTree 3 := .midState node17

private def node19 : MidTree 3 := .ask 12 ![.empty, node6, .empty]

private def node20 : MidTree 3 := .endState node19

private def node21 : MidTree 3 := .ask 0 ![.empty, node18, node20]

private def node22 : MidTree 3 := .endState node21

private def node23 : MidTree 3 := .ask 4 ![node22, .empty, .empty]

private def node24 : MidTree 3 := .endState node23

private def node25 : MidTree 3 := .ask 13 ![node16, .empty, node24]

private def node26 : MidTree 3 := .endState node25

private def node27 : MidTree 3 := .ask 0 ![.empty, node18, .empty]

private def node28 : MidTree 3 := .endState node27

private def node29 : MidTree 3 := .split 2 22 node0 node1

private def node30 : MidTree 3 := .endState node29

private def node31 : MidTree 3 := .ask 7 ![.empty, node30, node6]

private def node32 : MidTree 3 := .ask 18 ![.empty, .empty, .empty]

private def node33 : MidTree 3 := .endState node32

private def node34 : MidTree 3 := .split 1 22 node33 node8

private def node35 : MidTree 3 := .split 1 22 node6 node8

private def node36 : MidTree 3 := .split 0 22 node34 node35

private def node37 : MidTree 3 := .split 1 14 node6 node36

private def node38 : MidTree 3 := .ask 7 ![.empty, node30, node37]

private def node39 : MidTree 3 := .split 1 16 node38 node1

private def node40 : MidTree 3 := .split 2 21 node0 node1

private def node41 : MidTree 3 := .split 0 22 node40 node40

private def node42 : MidTree 3 := .split 2 27 node41 node1

private def node43 : MidTree 3 := .endState node42

private def node44 : MidTree 3 := .ask 7 ![.empty, node43, .empty]

private def node45 : MidTree 3 := .split 2 31 node39 node44

private def node46 : MidTree 3 := .split 1 10 node31 node45

private def node47 : MidTree 3 := .split 2 22 node0 node46

private def node48 : MidTree 3 := .endState node47

private def node49 : MidTree 3 := .ask 11 ![node48, .empty, node4]

private def node50 : MidTree 3 := .endState node49

private def node51 : MidTree 3 := .ask 4 ![node28, node50, .empty]

private def node52 : MidTree 3 := .endState node39

private def node53 : MidTree 3 := .midState node1

private def node54 : MidTree 3 := .ask 11 ![node52, node53, .empty]

private def node55 : MidTree 3 := .split 0 13 node51 node54

private def node56 : MidTree 3 := .split 0 13 node51 node1

private def node57 : MidTree 3 := .split 1 20 node55 node56

private def node58 : MidTree 3 := .endState node57

private def node59 : MidTree 3 := .ask 20 ![.empty, node26, node58]

private def node60 : MidTree 3 := .split 2 20 node5 node1

private def node61 : MidTree 3 := .midState node60

private def node62 : MidTree 3 := .midState node29

private def node63 : MidTree 3 := .split 1 24 node4 node62

private def node64 : MidTree 3 := .split 0 10 node63 node9

private def node65 : MidTree 3 := .split 1 20 node4 node64

private def node66 : MidTree 3 := .split 0 14 node65 node9

private def node67 : MidTree 3 := .split 1 13 node4 node66

private def node68 : MidTree 3 := .ask 11 ![.empty, node61, node67]

private def node69 : MidTree 3 := .endState node68

private def node70 : MidTree 3 := .ask 9 ![.empty, .empty, node9]

private def node71 : MidTree 3 := .midState node70

private def node72 : MidTree 3 := .ask 7 ![.empty, node9, .empty]

private def node73 : MidTree 3 := .endState node72

private def node74 : MidTree 3 := .ask 20 ![.empty, node71, node73]

private def node75 : MidTree 3 := .endState node74

private def node76 : MidTree 3 := .ask 16 ![node75, .empty, .empty]

private def node77 : MidTree 3 := .endState node76

private def node78 : MidTree 3 := .ask 7 ![node69, .empty, node77]

private def node79 : MidTree 3 := .endState node78

private def node80 : MidTree 3 := .ask 17 ![.empty, .empty, .empty]

private def node81 : MidTree 3 := .ask 20 ![.empty, node71, .empty]

private def node82 : MidTree 3 := .endState node81

private def node83 : MidTree 3 := .split 2 19 node0 node1

private def node84 : MidTree 3 := .split 0 18 node83 node83

private def node85 : MidTree 3 := .split 2 12 node0 node84

private def node86 : MidTree 3 := .endState node85

private def node87 : MidTree 3 := .ask 13 ![.empty, node86, .empty]

private def node88 : MidTree 3 := .split 2 17 node0 node1

private def node89 : MidTree 3 := .endState node88

private def node90 : MidTree 3 := .split 1 18 node62 node9

private def node91 : MidTree 3 := .split 0 18 node90 node90

private def node92 : MidTree 3 := .split 1 25 node91 node9

private def node93 : MidTree 3 := .ask 13 ![.empty, node89, node92]

private def node94 : MidTree 3 := .split 1 24 node5 node93

private def node95 : MidTree 3 := .split 2 8 node87 node94

private def node96 : MidTree 3 := .ask 13 ![.empty, node89, node9]

private def node97 : MidTree 3 := .split 1 29 node95 node96

private def node98 : MidTree 3 := .split 2 17 node97 node1

private def node99 : MidTree 3 := .endState node98

private def node100 : MidTree 3 := .ask 9 ![node99, .empty, node9]

private def node101 : MidTree 3 := .endState node100

private def node102 : MidTree 3 := .ask 16 ![node82, node101, .empty]

private def node103 : MidTree 3 := .split 0 26 node80 node102

private def node104 : MidTree 3 := .split 1 23 node5 node93

private def node105 : MidTree 3 := .endState node104

private def node106 : MidTree 3 := .midState node0

private def node107 : MidTree 3 := .ask 9 ![node105, node106, .empty]

private def node108 : MidTree 3 := .split 0 26 node107 node102

private def node109 : MidTree 3 := .split 1 20 node103 node108

private def node110 : MidTree 3 := .endState node109

private def node111 : MidTree 3 := .ask 0 ![.empty, node79, node110]

private def node112 : MidTree 3 := .split 0 20 node59 node111

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node112.check 20 ![4,7,9] ![2,4,5] (.full 20) 6 none (.full 20) = true := by decide

theorem reject (s : CenteredState 3 20) :
    ¬ MidSurvives 20 ![4,7,9] ![2,4,5] (.full 20) 6 s :=
  node112.sound _ _ _ _ _ dead (fun i => ⟨Nat.zero_le _,Nat.le_of_lt_succ (s i).isLt⟩)

end Patrolling.Midpoint479

namespace Patrolling.Midpoint81419

private def node0 : MidTree 3 := .ask 40 ![.empty, .empty, .empty]

private def node1 : MidTree 3 := .ask 0 ![.empty, .empty, .empty]

private def node2 : MidTree 3 := .split 2 41 node0 node1

private def node3 : MidTree 3 := .midState node2

private def node4 : MidTree 3 := .ask 41 ![.empty, .empty, .empty]

private def node5 : MidTree 3 := .endState node4

private def node6 : MidTree 3 := .split 2 38 node4 node1

private def node7 : MidTree 3 := .midState node6

private def node8 : MidTree 3 := .endState node1

private def node9 : MidTree 3 := .split 1 40 node7 node8

private def node10 : MidTree 3 := .split 0 54 node5 node9

private def node11 : MidTree 3 := .split 1 54 node10 node8

private def node12 : MidTree 3 := .ask 19 ![.empty, node3, node11]

private def node13 : MidTree 3 := .endState node12

private def node14 : MidTree 3 := .endState node0

private def node15 : MidTree 3 := .ask 21 ![.empty, .empty, node14]

private def node16 : MidTree 3 := .midState node15

private def node17 : MidTree 3 := .ask 38 ![.empty, .empty, .empty]

private def node18 : MidTree 3 := .endState node17

private def node19 : MidTree 3 := .ask 24 ![.empty, node18, .empty]

private def node20 : MidTree 3 := .endState node19

private def node21 : MidTree 3 := .ask 0 ![.empty, node16, node20]

private def node22 : MidTree 3 := .endState node21

private def node23 : MidTree 3 := .ask 8 ![node22, .empty, .empty]

private def node24 : MidTree 3 := .endState node23

private def node25 : MidTree 3 := .ask 27 ![node13, .empty, node24]

private def node26 : MidTree 3 := .endState node25

private def node27 : MidTree 3 := .ask 0 ![.empty, node16, .empty]

private def node28 : MidTree 3 := .endState node27

private def node29 : MidTree 3 := .split 2 44 node4 node1

private def node30 : MidTree 3 := .endState node29

private def node31 : MidTree 3 := .ask 39 ![.empty, .empty, .empty]

private def node32 : MidTree 3 := .endState node31

private def node33 : MidTree 3 := .ask 14 ![.empty, node30, node32]

private def node34 : MidTree 3 := .ask 36 ![.empty, .empty, .empty]

private def node35 : MidTree 3 := .endState node34

private def node36 : MidTree 3 := .ask 37 ![.empty, .empty, .empty]

private def node37 : MidTree 3 := .split 2 42 node0 node1

private def node38 : MidTree 3 := .split 1 38 node37 node37

private def node39 : MidTree 3 := .split 0 44 node38 node38

private def node40 : MidTree 3 := .split 2 36 node36 node39

private def node41 : MidTree 3 := .midState node40

private def node42 : MidTree 3 := .split 1 44 node35 node41

private def node43 : MidTree 3 := .split 1 44 node18 node41

private def node44 : MidTree 3 := .split 0 44 node42 node43

private def node45 : MidTree 3 := .split 1 29 node18 node44

private def node46 : MidTree 3 := .ask 14 ![.empty, node30, node45]

private def node47 : MidTree 3 := .split 1 32 node46 node1

private def node48 : MidTree 3 := .split 2 40 node31 node1

private def node49 : MidTree 3 := .split 0 44 node48 node48

private def node50 : MidTree 3 := .split 2 54 node49 node1

private def node51 : MidTree 3 := .endState node50

private def node52 : MidTree 3 := .midState node1

private def node53 : MidTree 3 := .split 1 53 node5 node52

private def node54 : MidTree 3 := .split 1 35 node18 node53

private def node55 : MidTree 3 := .ask 14 ![.empty, node51, node54]

private def node56 : MidTree 3 := .split 2 63 node47 node55

private def node57 : MidTree 3 := .split 1 21 node33 node56

private def node58 : MidTree 3 := .split 2 44 node4 node57

private def node59 : MidTree 3 := .endState node58

private def node60 : MidTree 3 := .ask 22 ![node59, .empty, node5]

private def node61 : MidTree 3 := .endState node60

private def node62 : MidTree 3 := .ask 8 ![node28, node61, .empty]

private def node63 : MidTree 3 := .endState node36

private def node64 : MidTree 3 := .split 1 40 node37 node37

private def node65 : MidTree 3 := .split 0 44 node64 node64

private def node66 : MidTree 3 := .split 2 36 node17 node65

private def node67 : MidTree 3 := .midState node66

private def node68 : MidTree 3 := .split 1 46 node63 node67

private def node69 : MidTree 3 := .split 1 46 node18 node67

private def node70 : MidTree 3 := .split 0 44 node68 node69

private def node71 : MidTree 3 := .split 1 30 node18 node70

private def node72 : MidTree 3 := .ask 14 ![.empty, node30, node71]

private def node73 : MidTree 3 := .split 1 34 node72 node1

private def node74 : MidTree 3 := .endState node73

private def node75 : MidTree 3 := .ask 22 ![node74, node52, .empty]

private def node76 : MidTree 3 := .split 0 28 node62 node75

private def node77 : MidTree 3 := .split 0 36 node61 node52

private def node78 : MidTree 3 := .ask 8 ![node28, node77, .empty]

private def node79 : MidTree 3 := .split 1 41 node76 node78

private def node80 : MidTree 3 := .endState node79

private def node81 : MidTree 3 := .ask 41 ![.empty, node26, node80]

private def node82 : MidTree 3 := .midState node29

private def node83 : MidTree 3 := .split 1 41 node5 node82

private def node84 : MidTree 3 := .split 0 28 node83 node8

private def node85 : MidTree 3 := .split 1 27 node5 node84

private def node86 : MidTree 3 := .ask 22 ![.empty, node3, node85]

private def node87 : MidTree 3 := .endState node86

private def node88 : MidTree 3 := .ask 19 ![.empty, .empty, node8]

private def node89 : MidTree 3 := .midState node88

private def node90 : MidTree 3 := .ask 14 ![.empty, node8, .empty]

private def node91 : MidTree 3 := .endState node90

private def node92 : MidTree 3 := .ask 41 ![.empty, node89, node91]

private def node93 : MidTree 3 := .endState node92

private def node94 : MidTree 3 := .ask 33 ![node93, .empty, .empty]

private def node95 : MidTree 3 := .endState node94

private def node96 : MidTree 3 := .ask 14 ![node87, .empty, node95]

private def node97 : MidTree 3 := .endState node96

private def node98 : MidTree 3 := .ask 35 ![.empty, .empty, .empty]

private def node99 : MidTree 3 := .ask 41 ![.empty, node89, .empty]

private def node100 : MidTree 3 := .endState node99

private def node101 : MidTree 3 := .split 2 41 node4 node1

private def node102 : MidTree 3 := .split 0 38 node101 node101

private def node103 : MidTree 3 := .split 2 27 node4 node102

private def node104 : MidTree 3 := .endState node103

private def node105 : MidTree 3 := .midState node17

private def node106 : MidTree 3 := .split 1 28 node105 node8

private def node107 : MidTree 3 := .split 1 46 node106 node8

private def node108 : MidTree 3 := .ask 27 ![.empty, node104, node107]

private def node109 : MidTree 3 := .split 2 37 node4 node1

private def node110 : MidTree 3 := .endState node109

private def node111 : MidTree 3 := .split 2 40 node0 node1

private def node112 : MidTree 3 := .split 1 44 node48 node111

private def node113 : MidTree 3 := .split 0 38 node112 node112

private def node114 : MidTree 3 := .split 2 46 node113 node1

private def node115 : MidTree 3 := .midState node114

private def node116 : MidTree 3 := .split 1 37 node115 node8

private def node117 : MidTree 3 := .split 0 38 node116 node116

private def node118 : MidTree 3 := .split 1 52 node117 node8

private def node119 : MidTree 3 := .ask 27 ![.empty, node110, node118]

private def node120 : MidTree 3 := .split 1 49 node31 node119

private def node121 : MidTree 3 := .split 2 18 node108 node120

private def node122 : MidTree 3 := .ask 27 ![.empty, node110, node8]

private def node123 : MidTree 3 := .split 1 60 node121 node122

private def node124 : MidTree 3 := .split 2 37 node123 node1

private def node125 : MidTree 3 := .endState node124

private def node126 : MidTree 3 := .ask 19 ![node125, .empty, node8]

private def node127 : MidTree 3 := .endState node126

private def node128 : MidTree 3 := .ask 33 ![node100, node127, .empty]

private def node129 : MidTree 3 := .split 0 54 node98 node128

private def node130 : MidTree 3 := .split 1 42 node48 node48

private def node131 : MidTree 3 := .split 0 38 node130 node130

private def node132 : MidTree 3 := .split 2 46 node131 node1

private def node133 : MidTree 3 := .midState node132

private def node134 : MidTree 3 := .split 1 36 node133 node8

private def node135 : MidTree 3 := .split 0 38 node134 node134

private def node136 : MidTree 3 := .split 1 51 node135 node8

private def node137 : MidTree 3 := .ask 27 ![.empty, node110, node136]

private def node138 : MidTree 3 := .split 1 48 node17 node137

private def node139 : MidTree 3 := .endState node138

private def node140 : MidTree 3 := .midState node0

private def node141 : MidTree 3 := .ask 19 ![node139, node140, .empty]

private def node142 : MidTree 3 := .split 0 54 node141 node128

private def node143 : MidTree 3 := .split 1 41 node129 node142

private def node144 : MidTree 3 := .endState node143

private def node145 : MidTree 3 := .ask 0 ![.empty, node97, node144]

private def node146 : MidTree 3 := .split 0 41 node81 node145

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem dead : node146.check 41 ![8,14,19] ![4,7,10] (.full 41) 6 none (.full 41) = true := by decide

theorem reject (s : CenteredState 3 41) :
    ¬ MidSurvives 41 ![8,14,19] ![4,7,10] (.full 41) 6 s :=
  node146.sound _ _ _ _ _ dead (fun i => ⟨Nat.zero_le _,Nat.le_of_lt_succ (s i).isLt⟩)

end Patrolling.Midpoint81419
