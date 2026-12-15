import P.BoundedAnalyticChartOfPrime_M56266
import P.NormKroneckerEqMul_M18682
import P.TorusLieLiftExpressionBound_M54977

set_option autoImplicit false
namespace is_admissible_matrix.AnalyticFieldExtensions
open SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth differentiable_function_integral_estimate

theorem separation_criterion_of_field_matrices (deriv_eq_sub_base_value : holds_for_admissible_forms.mutual_dependence_and_separation_1) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (c0 : holds_for_admissible_forms.uniformized_torsion_subgroup) (ci : holds_for_admissible_forms.analytic_local_inverse_criterion) (c2 : holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws) (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring)
    (matrix_lattice_of_coprime_level : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (h3 : scalar_extension_condition_1.binary_cubic_covariant) (re : weighted_degree_sequence_condition.intermediate_field_specialization_principle) (exists_polynomial_relations_of_integral : weighted_degree_sequence_condition.embedding_conjugacy_condition) (op : weighted_degree_sequence_condition.intermediate_field_valuation_bound_7) (level_subgroup_of_matrix_and_polynomial : finite_place_chordal_distance_properties.level_subgroup) (polynomial_bound_of_joint_filtration : PolynomialMatrix_4.analytic_height_condition)
    (f2 : MatrixSubmoduleGeometry.joint_observable_filtration) (c1 : MatrixSubmoduleGeometry.exists_dvd_of_box_dimension) (X : B.BlockMatrixModel) (card_budget_le : analytic_continuation_condition_4) (exists_congruent_lift_of_small_coordinates : square_corner_number_field_polynomial_condition) (hq : ∀ g M, 0 < M → ∀ U, U ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition U)
    (polynomial_matrix_of_admissible : finite_polynomial_family_for_frames) (lc : differentiable_function_integral_estimate.L.torus_lie_lift_expression_bound) :
    ∀ g M, Ari_100 8 g M → ∀ r R, rep_top_eq_smul g r M R → uniform_level_bound g r M (PolynomialMatrix_4.E 42 R) := fun g M lv r R exists_common_period_mod_ideal => by
  have height_succ_le_pow_two : Ari_100 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono (by norm_num) _)).trans lv.2⟩
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two).pure.1.1.exi_138.mono exists_common_period_mod_ideal.1
  refine field_reduction_of_mutual_dependence deriv_eq_sub_base_value h_le_2310 tensor_valuation_bound c0 ci c2 p1 matrix_lattice_of_coprime_level h3 re exists_polynomial_relations_of_integral op level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration f2 c1 X card_budget_le (exists_congruent_lift_of_small_coordinates g M height_succ_le_pow_two) (hq g M lv.1) polynomial_matrix_of_admissible height_succ_le_pow_two exists_common_period_mod_ideal ?_
  rw [← PolynomialMatrix_4.exp_iterate_add 40 1]
  exact lc _ M lv.exists_auxiliary_constant _ _ ⟨PolynomialMatrix_4.exists_alg_hom_of_relations 1 exists_common_period_mod_ideal.1, (add_add_add_comm g g r r).trans_le (differentiable_function_integral_estimate.R.exists_quartic_theta_relation hR exists_common_period_mod_ideal.2 exists_common_period_mod_ideal.2)⟩
end is_admissible_matrix.AnalyticFieldExtensions
