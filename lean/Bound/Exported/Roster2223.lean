import Bound.RosterGame

namespace Patrolling

def rosterCells_2223 : CenteredBox 4 := ![(0,17), (1,17), (1,18), (0,18)]

private def t0 : CenteredTree 4 := .ask 9 ![.skip, .skip, .skip, .skip]

private def t1 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, .skip]

private def t2 : CenteredTree 4 := .cut 3 8 t0 t1

private def t3 : CenteredTree 4 := .ask 7 ![.skip, .skip, t2, t1]

private def t4 : CenteredTree 4 := .ask 3 ![.skip, .skip, t2, t1]

private def t5 : CenteredTree 4 := .cut 1 9 t3 t4

private def t6 : CenteredTree 4 := .ask 7 ![.skip, .skip, t0, .skip]

private def t7 : CenteredTree 4 := .ask 3 ![.skip, .skip, t0, t1]

private def t8 : CenteredTree 4 := .cut 0 9 t6 t7

private def t9 : CenteredTree 4 := .cut 3 5 t8 t1

private def t10 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, t0]

private def t11 : CenteredTree 4 := .ask 5 ![t5, t9, t10, t1]

private def t12 : CenteredTree 4 := .cut 3 6 t6 t1

private def t13 : CenteredTree 4 := .cut 0 10 t6 t7

private def t14 : CenteredTree 4 := .cut 3 5 t13 t1

private def t15 : CenteredTree 4 := .ask 5 ![t5, t14, t10, t1]

private def t16 : CenteredTree 4 := .cut 0 7 t12 t15

private def t17 : CenteredTree 4 := .ask 5 ![t11, t16, t10, t1]

private def t18 : CenteredTree 4 := .cut 1 9 t6 t7

private def t19 : CenteredTree 4 := .ask 5 ![t18, t8, t0, .skip]

private def t20 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, t19]

private def t21 : CenteredTree 4 := .ask 5 ![t17, t20, t0, t1]

private def t22 : CenteredTree 4 := .ask 3 ![.skip, .skip, t10, t1]

private def t23 : CenteredTree 4 := .ask 5 ![.skip, t22, t10, t1]

private def t24 : CenteredTree 4 := .ask 7 ![t23, .skip, t0, .skip]

private def t25 : CenteredTree 4 := .ask 5 ![t21, t24, t0, .skip]

private def t26 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, t25]

private def t27 : CenteredTree 4 := .cut 3 5 t6 t1

private def t28 : CenteredTree 4 := .ask 3 ![.skip, .skip, .skip, t1]

private def t29 : CenteredTree 4 := .cut 0 9 t27 t28

private def t30 : CenteredTree 4 := .cut 2 14 t0 t29

private def t31 : CenteredTree 4 := .ask 5 ![t5, t30, t0, t1]

private def t32 : CenteredTree 4 := .cut 0 8 t6 t31

private def t33 : CenteredTree 4 := .ask 5 ![t31, t32, t0, .skip]

private def t34 : CenteredTree 4 := .ask 0 ![.skip, .skip, .skip, t33]

private def t35 : CenteredTree 4 := .ask 6 ![.skip, .skip, t34, t1]

private def t36 : CenteredTree 4 := .ask 8 ![.skip, .skip, .skip, t1]

private def t37 : CenteredTree 4 := .ask 6 ![t36, .skip, .skip, t0]

private def t38 : CenteredTree 4 := .ask 6 ![.skip, .skip, .skip, t0]

private def t39 : CenteredTree 4 := .ask 2 ![t1, .skip, .skip, .skip]

private def t40 : CenteredTree 4 := .cut 3 12 t0 t39

private def t41 : CenteredTree 4 := .cut 2 8 t38 t40

private def t42 : CenteredTree 4 := .cut 0 3 t41 t1

private def t43 : CenteredTree 4 := .ask 8 ![.skip, .skip, .skip, .skip]

private def t44 : CenteredTree 4 := .cut 3 9 t43 t1

private def t45 : CenteredTree 4 := .ask 6 ![t44, .skip, .skip, t0]

private def t46 : CenteredTree 4 := .cut 3 9 t0 t1

private def t47 : CenteredTree 4 := .ask 2 ![t46, .skip, .skip, t0]

private def t48 : CenteredTree 4 := .cut 1 7 t45 t47

private def t49 : CenteredTree 4 := .ask 4 ![t1, t42, t48, t0]

private def t50 : CenteredTree 4 := .cut 2 10 t49 t39

private def t51 : CenteredTree 4 := .cut 1 8 t45 t47

private def t52 : CenteredTree 4 := .ask 4 ![t1, t42, t51, t0]

private def t53 : CenteredTree 4 := .ask 4 ![t1, t50, t52, .skip]

private def t54 : CenteredTree 4 := .ask 9 ![.skip, .skip, .skip, t53]

private def t55 : CenteredTree 4 := .ask 7 ![t23, .skip, t54, .skip]

private def t56 : CenteredTree 4 := .ask 4 ![t35, .skip, t37, t55]

private def t57 : CenteredTree 4 := .ask 4 ![t10, t37, .skip, t0]

private def t58 : CenteredTree 4 := .ask 2 ![t20, .skip, .skip, t0]

private def t59 : CenteredTree 4 := .ask 2 ![t20, .skip, t57, .skip]

private def t60 : CenteredTree 4 := .ask 5 ![t22, .skip, t58, t59]

private def t61 : CenteredTree 4 := .ask 7 ![t23, t60, t0, .skip]

private def t62 : CenteredTree 4 := .ask 2 ![t26, t56, t57, t61]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem verified : t62.checkWithin 9 ![2,2,2,3] 8 rosterCells_2223 rosterCells_2223 = true := by decide

theorem roster_2223_dead (s : CenteredState 4 9) (hs : rosterCells_2223.contains s) :
    ¬ CenteredSurvivesWithin 9 ![2,2,2,3] rosterCells_2223 8 s :=
  t62.soundWithin ![2,2,2,3] verified hs

end Patrolling
