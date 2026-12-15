module

public import P.ExistsUniformNormImaginaryBounds_M12866
public import P.FiniteTypeOfOpenFiberPoint_M20817

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w_arith.AnalyticHypotheses

open Matrix

theorem exists_unimodular_period_transform_of_pos_def {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ real_period_matrix_condition (integral_matrix_transform U Y) :=
  FiniteMatrixOperators.DisjointConjugateSupports.exists_reduced_triangular_decomposition_1 g Y hY

end w_arith.AnalyticHypotheses
