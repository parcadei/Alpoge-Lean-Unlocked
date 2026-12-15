import P.ExistsLimitPolynomialSystem_M99653
import P.MapAevalEqZeroOfKerLe_M39382
import P.HomogeneousSystemOfIntegralExtension_M46061
import P.TrdegOfIndependentCoordinatePolynomial_M91825
import P.AnalyticAtLinearApplyOfLocalSum_M83495
import P.TransferOfClosedPreimages_M34483
import P.ExistsUniformAdjointResidualBound_M35688
import P.NumberFieldEvaluationEstimate_M63974
import P.BoxDivisibilityOfSeparation_M50928
import P.ExistsUniformLocalOscillationBound_M24570
import P.IterateTwiceEqSelfComp_M92399
import P.CoordinateExtensionality_M40409
import P.ArithmeticImageAnalyticLocus_M78784
import P.SiegelDerivativeTransfer_M99140

set_option autoImplicit false
namespace ArithmeticMatrix.matrix_analytic_at

theorem valuation_extension_of_height (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : simultaneous_projective_realization :=
  have pt := matrix_analytic_at.homogeneous_system_of_integral_extension a
  have b := eval_eq_zero_of_aeval_eq_zero_of_indep a.l.scalar_field_condition
  have t := transfer_of_closed_preimages a b pt
  have f := exists_homogeneous_of_bounded_polynomial b a.l.scalar_field_condition a.l.analytic_matrix_condition_20 pt OrthogonalMatrixSplitting.analytic_curve_condition_holds
  coordinate_extensionality a (bounded_transcendence_basis_and_generators.exists_limit_polynomial_system a y) b pt (ConjugateIntegralOrder.exists_uniform_integral_span_bound a pt t) f
    (box_divisibility_of_separation ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20⟩ a.l.module_condition_1 a.G.f.siegel_coordinate_condition a.b.hB1 a.b.adm_100 a.a.matrix_differential_condition_16 b t f)
    (has_scaled_derivative_denominators.is_term_grouped_coefficients a b pt t f OrthogonalMatrixSplitting.number_field_evaluation_estimate S.algebraic_adjoin_of_dimension_gap) (Eq.exists_polynomial_relations_of_integral a b pt) (ZeroFreePolydisc.analytic_matrix_of_height_bound x.cone S.PrimeIdealEstimates.uniform_submodule_bounds S.algebraic_adjoin_of_dimension_gap)
theorem complex_matrix_of_weights_and_valuation (a : EmbeddingWeightHypotheses) (d : simultaneous_projective_realization) : height_bounds_of_matrix_differential := complex_matrix_of_polynomial_and_valuation
  (is_admissible_matrix.subfield_descent.siegel_polynomial_transfer a.G.f a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 a.l.module_condition_1 a.l.analytic_matrix_condition_3 a.l.matrix_module_condition_1 a.k.analytic_differential_condition_74 a.b.hB1 a.b.analytic_number_field_condition a.b.adm_100 a.b.finite_index_condition_24
    a.b.admissible_submodule_condition_1 a.b.group_admissibility a.b.module_compatibility a.a.matrix_differential_condition_16)
  (is_admissible_matrix.subfield_descent.siegel_derivative_transfer a.G.f a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 a.l.module_condition_1 a.l.analytic_matrix_condition_3 a.l.analytic_continuity_19 a.l.admissible_continuity a.l.finite_analytic_condition_6 a.k.analytic_differential_condition_74 a.b.hB1 a.b.analytic_number_field_condition
    a.b.adm_100 a.b.admissible_submodule_condition_1 a.b.group_admissibility a.b.module_compatibility a.a.matrix_differential_condition_16) d
theorem complex_matrix_of_lie_height (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) : height_bounds_of_matrix_differential := complex_matrix_of_weights_and_valuation a (valuation_extension_of_height a x y)

end ArithmeticMatrix.matrix_analytic_at
