import P.ExistsLevelThreeTranslate_M53154
import P.ValuationBoundOfDerivationStability_M38678
import P.BasePointFreeOfFrameComparison_M76267
import P.DefinableCoordinateBounds_M91345
import P.EstimateLeOfIndexLe_M72932

set_option autoImplicit false
namespace ArithmeticAlgebra.DirectSumDecomposition
open ArithmeticMatrix PolynomialMethods.B
theorem canonical_height_reduction (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (galois_valuation_estimate : matrix_descent_1) (go : differentiable_function_integral_estimate.square_corner_number_field_polynomial_condition) (li : intermediate_field_elimination_condition_1) (commuting_span_involution_bound : bounded_iterate_growth_witness) (sp : algebraic_ratio_approximation) (map_mul_epsilon_eq : corner_polynomial_specialization_condition) (mu : square_corner_polynomial_reduction_condition) :
    ∀ F, PolynomialMethods.GradedFractionGenerators F → valued_subfield_of_arithmetic_compatibility F :=
  polynomial_bound_of_continuation a.b.hB1 a.l.analytic_continuity_1 (exists_level_three_translate a go mu) (valuation_bound_of_derivation_stability x.lv go commuting_span_involution_bound sp map_mul_epsilon_eq mu) (base_point_free_of_frame_comparison li) (exists_adjoin_range_factorization a x weighted_projectors_mul_inverse galois_valuation_estimate)
end ArithmeticAlgebra.DirectSumDecomposition
