import Mathlib
import P.WeightedIrreducibilityBounds_M75648
import P.ValueDirectSumGeLogCard_M69426
import P.FgAdjoinAndIsTranscendenceBasis_M63070
import P.EvaluationOfPoleOrderNegOne_M63606
import P.DifferentialValuationBoundOfFiniteness_M21491
import P.ExistsUniformTraceBound_M65271
import P.ExistsUniformValuationBoundOfIsAlgebra_M71036
import P.EquivariantMapOfExtension_M34099
import P.ExistsRightInverseMinorBound_M96806
import P.FiniteSetEstimate_M63505
import P.CoefficientConditionOfFieldHypotheses_M53945
import P.PowLeSpanBoundedMonomials_M94557
import P.ValuationDetLeMulProd_M16311

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace LinearApproximation.local_derivation_condition

theorem complex_matrix_reduction_consequences : LinearApproximation.MatrixImplicationChain :=
  { alg := LinearApproximation.A.number_field_valuation_condition_holds_10
    exit := LinearApproximation.X.finite_family_measure_criterion
    pow_mem_span_of_homogeneous := LinearApproximation.B.finite_type_of_valuation_condition
    coeff_inl_false := LinearApproximation.polynomial_condition_of_finite_valuation_data
    linear_approximation_filter := LinearApproximation.differential_valuation_bound_of_finiteness
    lan := LinearApproximation.L.finite_set_estimate_1
    step := LinearApproximation.valuation_property_of_finite_bounds
    level_presentation_criterion := LinearApproximation.L.coefficient_condition_of_field_hypotheses
    det := LinearApproximation.B.modular_matrix_of_linear_independence
    reg := LinearApproximation.H.equivariant_map_of_extension
    hyp := LinearApproximation.H.valuation_bound_of_matrix_and_absolute_bounds
    linear_approximation_eq := LinearApproximation.finite_bound_of_valuation_and_absolute_bounds
    lie_102 := LinearApproximation.finite_family_of_lower_bound }

theorem independence_bounds_of_model_lifting_jump : LinearApproximation.differential_valuation_family_bound ∧ LinearApproximation.intermediate_field_valuation_extension_property ∧ LinearApproximation.polynomial_evaluation_hypothesis_2 := LinearApproximation.arithmetic_growth_of_auxiliary_bounds complex_matrix_reduction_consequences

end LinearApproximation.local_derivation_condition
