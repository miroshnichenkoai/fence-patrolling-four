import Bound.RosterGame

namespace Patrolling

def rosterCells_2334 : CenteredBox 4 := ![(1,23), (0,23), (1,24), (0,24)]

private def t0 : CenteredTree 4 := .ask 12 ![.skip, .skip, .skip, .skip]

private def t1 : CenteredTree 4 := .ask 9 ![.skip, .skip, t0, .skip]

private def t2 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, .skip]

private def t3 : CenteredTree 4 := .cut 3 8 t1 t2

private def t4 : CenteredTree 4 := .ask 3 ![.skip, t3, .skip, t1]

private def t5 : CenteredTree 4 := .cut 1 6 t4 t2

private def t6 : CenteredTree 4 := .ask 5 ![t5, t2, .skip, .skip]

private def t7 : CenteredTree 4 := .ask 9 ![.skip, .skip, .skip, t6]

private def t8 : CenteredTree 4 := .ask 12 ![.skip, .skip, .skip, t2]

private def t9 : CenteredTree 4 := .cut 3 11 t0 t2

private def t10 : CenteredTree 4 := .ask 3 ![.skip, t9, .skip, t0]

private def t11 : CenteredTree 4 := .ask 6 ![.skip, t8, t10, t0]

private def t12 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, t0]

private def t13 : CenteredTree 4 := .ask 8 ![t11, t12, .skip, t0]

private def t14 : CenteredTree 4 := .ask 3 ![.skip, t2, t13, .skip]

private def t15 : CenteredTree 4 := .ask 3 ![.skip, t2, .skip, .skip]

private def t16 : CenteredTree 4 := .cut 3 16 t0 t15

private def t17 : CenteredTree 4 := .cut 2 12 t11 t16

private def t18 : CenteredTree 4 := .ask 8 ![t17, t2, .skip, t0]

private def t19 : CenteredTree 4 := .ask 5 ![t14, t2, t18, .skip]

private def t20 : CenteredTree 4 := .ask 12 ![.skip, .skip, t7, t19]

private def t21 : CenteredTree 4 := .ask 8 ![t11, .skip, .skip, t0]

private def t22 : CenteredTree 4 := .cut 3 15 t0 t15

private def t23 : CenteredTree 4 := .ask 9 ![.skip, .skip, t22, t15]

private def t24 : CenteredTree 4 := .cut 2 17 t0 t23

private def t25 : CenteredTree 4 := .ask 7 ![t24, .skip, t0, .skip]

private def t26 : CenteredTree 4 := .ask 3 ![.skip, .skip, t21, t25]

private def t27 : CenteredTree 4 := .cut 0 10 t20 t26

private def t28 : CenteredTree 4 := .ask 9 ![.skip, .skip, t9, t2]

private def t29 : CenteredTree 4 := .ask 6 ![.skip, t28, t12, t2]

private def t30 : CenteredTree 4 := .ask 4 ![t29, .skip, t12, t2]

private def t31 : CenteredTree 4 := .ask 9 ![.skip, t30, t0, .skip]

private def t32 : CenteredTree 4 := .cut 1 11 t3 t29

private def t33 : CenteredTree 4 := .ask 4 ![t32, .skip, t12, t2]

private def t34 : CenteredTree 4 := .ask 8 ![.skip, t33, t0, .skip]

private def t35 : CenteredTree 4 := .cut 3 7 t34 t2

private def t36 : CenteredTree 4 := .ask 4 ![t35, .skip, t0, t2]

private def t37 : CenteredTree 4 := .ask 7 ![t31, t36, t0, .skip]

private def t38 : CenteredTree 4 := .ask 0 ![.skip, t27, .skip, t37]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verified : t38.checkWithin 12 ![2,3,3,4] 8 rosterCells_2334 rosterCells_2334 = true := by decide

theorem roster_2334_dead (s : CenteredState 4 12) (hs : rosterCells_2334.contains s) :
    ¬ CenteredSurvivesWithin 12 ![2,3,3,4] rosterCells_2334 8 s :=
  t38.soundWithin ![2,3,3,4] verified hs

end Patrolling
