import P.PolynomialAndDedekindConditionsOfLifti_M43514
import P.GeometricReductionOfBounds_M48298
import P.DifferentialEliminationBound_M98842
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M09430
import P.ExistsQuarticDuplicationMatrix_M79238
import P.ExistsRescaledParameterBounds_M60030
import P.ExistsIntermediateFieldWithIndepGenera_M95503
import P.FrobeniusSemilinearGeneration_M60583
import P.ExistsQuarticDuplicationMatrix_M46892

set_option autoImplicit false
namespace ArithmeticAlgebra.J
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.point_direction_relation ArithmeticAlgebra.Q
open PolynomialMethods.K.box_parametrization_principle differentiable_function_integral_estimate.J
theorem differential_generators_for_valuation_condition : DifferentialGeneratingSystem 6 (1 + 2) polynomial_growth_bound_14 := optional_place_transition (X := prime_matrix_hypothesis) (fun F g em n D μ₀ h R N b s is_compatible_lie_extension l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := FiniteSpan.simultaneous_growth_bounds embedding_weight_hypotheses lie_height_hypotheses_hold arithmetic_valuation_condition_holds measure_condition_nine.good F g n D μ₀ h γ r B 𝔲 e _ N s1 is_compatible_lie_extension (l.trans (lt_growth_function g R).le)
  have u : F (F R) ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := iterate_le_iterate_of_le_1 (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', CoordinateSubmodule.matrix_transform_bound_mono_1 s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) exists_map_of_aeval_eq_zero_iff
theorem sharp_mordell_bounds_of_abs_value_and_growth {S : DerivationEmbeddingInvariance} (x : ThetaGenerationHypotheses S) : number_field_zeta_condition := by
  have hx := bound_succ_of_transfer (PolynomialEvaluation_4.pderiv_weighted_sum_homogeneous embedding_weight_hypotheses number_field_valuation_condition_holds_6 eval_eq_zero_of_mapped_theta_vanishing arithmetic_valuation_condition_holds exists_bounded_conjugate_fields finite_condition_of_embedding_weight) (up (base_bound_of_witness x) 19 930) (geometric_reduction_of_bounds x).1
  have definable_coordinate_bounds := optional_place_transition (X := (LocalScaleSystem · S)) (Y := (theta_valuation_condition · S)) (fun F g p => ArithmeticProjectorData.exists_intermediate_field_with_indep_generators embedding_weight_hypotheses lie_height_hypotheses_hold (height_bound_of_subgroup_domain ⟨⟩) isi_100 (BasicConstructions.filter_topology_of_core ⟨⟩) exists_level_three_translate
    (DirectSumDecomposition.base_point_free_of_frame_comparison PolynomialMethods.B.FieldMatrixSubspaces.polynomial_expression_bound_map_of_monomials) F S g p.nm) (base_bound_of_witness x)
  have sz : DifferentialGeneratingSystem 6 1 lie_closed_subspace_expression_bound := fun _ g _ => PolynomialSubmodules_1.submodule_condition_of_graded_generators embedding_weight_hypotheses (modular_of_matrix_condition ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) arithmetic_valuation_condition_holds PolynomialMethods.B.FieldMatrixSubspaces.polynomial_expression_bound_map_of_monomials finite_scale_index.fib_100.bounded_integral_flat_relation.finite_matrix_growth_bound g
  have g := PolynomialMethods.J.graded_fraction_generators_of_six_le (m := 19) (by decide)
  obtain ⟨p, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩ := ana_103 (up (base_bound_of_witness x) 19 940) (ana_103 (up differential_generators_for_valuation_condition 19 940) (ana_103 (up rel_index_bound_and_finite_cover 19 940) (ana_103 (up (geometric_reduction_of_bounds x).2 19 940)
    (ana_103 (up hx 19 940) (ana_103 (up definable_coordinate_bounds 19 940) (up sz 19 940)))))) _ g le_rfl
  exact theta_level_of_graded_fraction_generators PolynomialMatrix_4.projection_sum_smul_eq_self (analytic_matrix_of_subgroup_domain ⟨⟩) (modular_of_matrix_condition ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) PolynomialSpecialization_20.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (FiniteGroupSets.opt embedding_weight_hypotheses (polynomial_condition_of_modular_matrix ⟨⟩) lie_height_hypotheses_hold.base
    (modular_of_matrix_condition ⟨⟩) (analytic_matrix_of_subgroup ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) (finite_submodule_of_subgroup_domain ⟨⟩) (height_bound_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup_domain ⟨⟩) (even_theta_of_subgroup ⟨⟩) (finite_matrix_of_subgroup_domain ⟨⟩) (field_polynomial_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup_domain_1 ⟨⟩) (degree_of_subgroup_domain ⟨⟩) (degree_condition_of_subgroup ⟨⟩) (height_of_subgroup_domain ⟨⟩)) finite_condition_of_embedding_weight map_linear_vector_field p.transfer_invariant_valuation_predicate.toGradedFractionGenerators
    (fun R r => (PolynomialMethods.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm bracket_quadratic_form_le definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations
theorem eventually_uniform_galois_estimate (h : ArithmeticDifferentials.FiniteScaleHypotheses) : number_field_zeta_condition := (PolynomialMethods.exists_explicit_unit_ratio_bounds (Foundations_1.fixed_subfield_valuation_of_core ⟨h⟩)).elim fun S n => sharp_mordell_bounds_of_abs_value_and_growth (theta_generation_of_finite_encoding ⟨h⟩ S n)
end ArithmeticAlgebra.J
