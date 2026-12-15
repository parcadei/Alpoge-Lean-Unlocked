module
public import P.IterateVerschiebungAdd_M44845
public import P.EvVariable_M40394
public import P.EvalWittCoordinate_M44024

@[expose] public section

namespace w_arith.V.CoprimeSumHypotheses

theorem auxiliary_poly_property : substitution_condition_of_polynomial_frame :=
  witt_coordinate_condition_holds_1 polynomial_system_condition_holds_1 polynomial_filtration_estimate

end w_arith.V.CoprimeSumHypotheses
