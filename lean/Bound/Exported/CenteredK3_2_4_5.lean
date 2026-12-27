import Bound.CenteredTree

namespace Patrolling

private def t0 : CenteredTree 3 := .ask 11 ![.skip, .skip, .skip]

private def t1 : CenteredTree 3 := .ask 0 ![.skip, .skip, .skip]

private def t2 : CenteredTree 3 := .cut 2 10 t0 t1

private def t3 : CenteredTree 3 := .cut 1 14 t0 t1

private def t4 : CenteredTree 3 := .ask 5 ![.skip, t2, t3]

private def t5 : CenteredTree 3 := .ask 6 ![.skip, .skip, t0]

private def t6 : CenteredTree 3 := .ask 10 ![.skip, .skip, .skip]

private def t7 : CenteredTree 3 := .ask 6 ![.skip, t6, .skip]

private def t8 : CenteredTree 3 := .ask 0 ![.skip, t5, t7]

private def t9 : CenteredTree 3 := .ask 2 ![t8, .skip, .skip]

private def t10 : CenteredTree 3 := .ask 7 ![t4, .skip, t9]

private def t11 : CenteredTree 3 := .ask 0 ![.skip, t5, .skip]

private def t12 : CenteredTree 3 := .cut 2 10 t6 t1

private def t13 : CenteredTree 3 := .cut 1 9 t0 t1

private def t14 : CenteredTree 3 := .ask 6 ![.skip, t12, t13]

private def t15 : CenteredTree 3 := .ask 4 ![t14, t2, t0]

private def t16 : CenteredTree 3 := .cut 0 7 t5 t15

private def t17 : CenteredTree 3 := .ask 2 ![t8, t16, t6]

private def t18 : CenteredTree 3 := .cut 2 12 t0 t1

private def t19 : CenteredTree 3 := .ask 4 ![t14, t18, t0]

private def t20 : CenteredTree 3 := .cut 1 10 t0 t1

private def t21 : CenteredTree 3 := .ask 6 ![.skip, t18, t20]

private def t22 : CenteredTree 3 := .ask 4 ![t21, t1, .skip]

private def t23 : CenteredTree 3 := .ask 11 ![.skip, .skip, t22]

private def t24 : CenteredTree 3 := .cut 0 13 t19 t23

private def t25 : CenteredTree 3 := .cut 0 10 t17 t24

private def t26 : CenteredTree 3 := .ask 2 ![t11, t25, .skip]

private def t27 : CenteredTree 3 := .ask 11 ![.skip, t10, t26]

private def t28 : CenteredTree 3 := .cut 1 7 t0 t1

private def t29 : CenteredTree 3 := .ask 6 ![.skip, t12, t28]

private def t30 : CenteredTree 3 := .ask 5 ![.skip, .skip, t1]

private def t31 : CenteredTree 3 := .ask 4 ![.skip, t1, .skip]

private def t32 : CenteredTree 3 := .ask 11 ![.skip, t30, t31]

private def t33 : CenteredTree 3 := .ask 9 ![t32, .skip, .skip]

private def t34 : CenteredTree 3 := .ask 4 ![t29, .skip, t33]

private def t35 : CenteredTree 3 := .cut 2 9 t0 t1

private def t36 : CenteredTree 3 := .ask 5 ![.skip, t35, t20]

private def t37 : CenteredTree 3 := .ask 7 ![t36, t0, .skip]

private def t38 : CenteredTree 3 := .ask 11 ![.skip, t30, .skip]

private def t39 : CenteredTree 3 := .cut 1 12 t0 t1

private def t40 : CenteredTree 3 := .ask 5 ![.skip, t2, t39]

private def t41 : CenteredTree 3 := .ask 7 ![t40, t35, t1]

private def t42 : CenteredTree 3 := .cut 0 14 t41 t30

private def t43 : CenteredTree 3 := .ask 9 ![t38, t42, .skip]

private def t44 : CenteredTree 3 := .cut 0 14 t37 t43

private def t45 : CenteredTree 3 := .ask 0 ![.skip, t34, t44]

private def t46 : CenteredTree 3 := .cut 0 10 t27 t45

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem verified : t46.check 11 ![2, 4, 5] 6 (.full 11) = true := by decide

theorem centered_k3_2_4_5_dead (s : CenteredState 3 11) : ¬ CenteredSurvives 11 ![2, 4, 5] 6 s :=
  t46.sound ![2, 4, 5] verified (fun i => ⟨Nat.zero_le _, Nat.le_of_lt_succ (s i).isLt⟩)

end Patrolling
