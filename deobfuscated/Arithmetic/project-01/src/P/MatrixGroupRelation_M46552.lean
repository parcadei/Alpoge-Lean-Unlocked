module
public import P.ModularMatrixReduction_M67755
public import P.ComplexMatrixConditionHolds_M06508
public import P.MatrixGroupResult_M76143
public import P.BoundedAdjointLattice_M33340
public import P.ComplexMatrixResult_M91537
public import P.ThetaCharacteristicZero_M67249
public import P.ComplexMatrixCriterion_M21398

@[expose] public section

namespace w_arith.AbelianHeights_1

theorem matrix_group_relation : complex_matrix_phase_condition :=
  modular_matrix_reduction complex_matrix_condition_holds_2 matrix_group_result
    modular_matrix_condition_holds_1 complex_matrix_result_1
    finite_matrix_result_1 complex_matrix_criterion_2

end w_arith.AbelianHeights_1
