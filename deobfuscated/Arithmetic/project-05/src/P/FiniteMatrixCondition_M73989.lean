module
public import P.BinaryFormChangeOfVariables_M07793

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

theorem finite_matrix_condition_47 : arithmetic_lift_condition := by
  intro F _ δ f g h M N hfg hgh x
  have hmul : ((N * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (N : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) := Units.val_mul N M
  rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hgh, hfg]

end w_arith.uniform_boundedness_of_preperiodic_points
