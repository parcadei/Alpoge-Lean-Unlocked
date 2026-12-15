import P.NumberFieldOfFiniteAlgebra_M40337
import P.ExistsScaleForLowerBoundOrSumDecay_M97692
import P.UniformDifferentialBoundAfterExtension_M96133
import P.ScalarExtensionValuationEstimate_M97293
import P.ExistsUniformAnalyticMatrixConstant_M04579
import P.DivisorSectionValuationBound_M11725
import P.PowRatioBoundsOfMulEq_M92441
import P.FiniteFamilyConditionHolds_M77544
import P.ExistsColumnChoiceForDetProduct_M98132
import P.ScalarExtensionValuationProperty_M28964
import P.NormKroneckerEqMul_M82567

set_option autoImplicit false
namespace ArithmeticAlgebra.R
open finite_scale_index ArithmeticMatrix BasicConstructions
theorem finite_type_criterion : local_valuation_bound_of_finite_reduction :=
  have rel := SiegelGeometry.weighted_degree_sequence_condition.I.norm_bound_of_valuation_condition (scaled_corrections_mem_of_paired_core ⟨⟩) (scalar_extension_field_of_core ⟨⟩)
  have fr := PolynomialMethods.analytic_descent_1.exists_embedding_transcendental_image (polynomial_condition_of_paired_core_2 ⟨⟩) (polynomial_condition_of_paired_core_3 ⟨⟩)
  have exists_iterate_stable_prime_subset := lie_matrix_subgroup.LocalArithmetic.height_bound_of_nondegenerate_trace lie_height_hypotheses_hold.lv lie_height_hypotheses_hold.count_le_succ_height_mul_pi lie_height_hypotheses_hold.polynomial_continuity_2 lie_height_hypotheses_hold.lie_normalizer_reduction_1 (differential_extension_of_paired_core_1 ⟨⟩)
    (SiegelGeometry.weighted_degree_sequence_condition.bounded_range_of_theta_integral (differential_continuity_of_paired_core_2 ⟨⟩) (weighted_degree_analytic_differential ⟨⟩) (weighted_degree_analytic_bound ⟨⟩) (weighted_degree_polynomial_condition ⟨⟩)) (SiegelGeometry.weighted_degree_sequence_condition.exp_bound_of_log_bound SiegelGeometry.weighted_degree_sequence_condition.logarithmic_polynomial_estimate)
    (differentiability_of_paired_core_1 ⟨⟩) (even_theta_of_core ⟨⟩) (PolynomialMethods.H.G.pow_ratio_bounds_of_mul_eq lie_height_hypotheses_hold.ch lie_height_hypotheses_hold.aut lie_height_hypotheses_hold.lv lie_height_hypotheses_hold.count_le_succ_height_mul_pi lie_height_hypotheses_hold.polynomial_continuity_2 lie_height_hypotheses_hold.lie_normalizer_reduction_1 (weighted_differentiability_of_core ⟨⟩) SiegelGeometry.weighted_degree_sequence_condition.polynomial_model_condition_holds_1)
  have lv := H.E.uniform_differential_bound_after_extension lie_height_hypotheses_hold.analytic_condition_of_graded_generators lie_height_hypotheses_hold.ub (admissible_forms_of_paired_core ⟨⟩) (weierstrass_arithmetic_of_paired_core ⟨⟩) (differential_extension_of_paired_core ⟨⟩) (differential_extension_of_paired_core_1 ⟨⟩) (scaled_corrections_mem_of_paired_core ⟨⟩) (scalar_extension_arithmetic_condition ⟨⟩)
    (scalar_extension_matrix_of_core ⟨⟩) (joint_observable_filtration_of_paired_core ⟨⟩) rel (SiegelGeometry.weighted_degree_sequence_condition.constraint_indicator_product.polynomial_condition_of_continuity_2 (finite_chordal_distance_of_core ⟨⟩) (scalar_extension_arithmetic_condition ⟨⟩) (differential_continuity_of_paired_core ⟨⟩)) (intermediate_valuation_bound_of_paired_core ⟨⟩)
    (modular_condition_of_paired_core ⟨⟩) (valuative_field_of_core ⟨⟩) (polynomial_property_of_core ⟨⟩) (valuation_extension_of_core_2 ⟨⟩) (prime_field_of_core ⟨⟩) (valuation_extension_hypothesis_of_paired_core ⟨⟩) (weighted_degree_of_paired_core_2 ⟨⟩)
    (valuation_polynomial_of_paired_core ⟨⟩) (norm_group_of_paired_core ⟨⟩) (finite_condition_of_paired_core ⟨⟩) exists_iterate_stable_prime_subset
  ArithmeticMatrix.R.C.siegel_geometry_of_local_compatibility embedding_weight_hypotheses.wt (ArithmeticMatrix.R.C.uniform_points_of_valuation_extension_1 PolynomialMatrix_4.scalar_extension_polynomial_property PolynomialMatrix_4.scalar_extension_valuation_property (scalar_extension_field_of_core ⟨⟩) rel (valuation_compatibility_of_paired_core ⟨⟩) (prime_field_of_paired_core_1 ⟨⟩) (intermediate_field_of_paired_core_1 ⟨⟩)
      (valuation_extension_of_paired_core_2 ⟨⟩) (siegel_condition_of_paired_core ⟨⟩) lie_height_hypotheses_hold.count_le_succ_height_mul_pi embedding_weight_hypotheses.wt o.correspondence_growth_of_paired_core (MatrixOrder_1.valuation_of_polynomial_analyticity core_data_1.m0 core_data_1.k core_data_1.polynomial_analyticity_of_continuity) lv)
    (H.U.AffineLieDomainMap.finite_condition_of_arithmetic_valuation_1 embedding_weight_hypotheses.wt embedding_weight_hypotheses.h0 PolynomialMethods.analytic_descent_1.Pol_101.local_height_condition_holds_4 fr (valuation_extension_of_paired_core_2 ⟨⟩) (arithmetic_valuation_of_paired_core_1 ⟨⟩))
    (H.U.AffineLieDomainMap.arithmetic_descent_of_monodromy embedding_weight_hypotheses.wt embedding_weight_hypotheses.h0 PolynomialMethods.analytic_descent_1.field_tower_derivation_property_of_uniformity PolynomialMethods.analytic_descent_1.mono PolynomialMethods.analytic_descent_1.Pol_101.local_height_condition_holds_4 fr
      (H.PolynomialValuation_9.GradedPolynomialFractions.exists_ring_hom_of_fraction_relations (valuation_extension_of_paired_core_2 ⟨⟩) (polynomial_condition_of_paired_core_3 ⟨⟩) (valuative_polynomial_of_core ⟨⟩) (valuation_mv_polynomial_of_core ⟨⟩) (algebra_valuation_of_paired_core ⟨⟩)))
theorem arithmetic_bound_of_local_comparison {F : ℕ → ℕ} (g : PolynomialMethods.GradedFractionGenerators F) {S : DerivationEmbeddingInvariance} (h : ∀ D R, PolynomialMethods.HeightGrowthBounds D R → PolynomialMethods.H.GeneratedFunctionAlgebra S D (F R)) : square_corner_number_field_condition (PolynomialMethods.mem_succ_of_bounded_iteration F) S :=
  number_field_of_finite_algebra o.operator_relations_of_anticommutation PolynomialMethods.H.finite_family_condition_holds_5 finite_type_criterion g h
end ArithmeticAlgebra.R
