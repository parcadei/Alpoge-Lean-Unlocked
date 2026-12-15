import P.SiegelGeometryCoreHypotheses_M96582
import P.ModularOfMatrixCondition_M02396
import P.InvProductPosAndLeInvMulPow_M81930
import P.SubgroupOfCoordinatePolynomial_M83988
import P.PolynomialMatrixOfAdmissible_M03899
import P.Core_M30635

set_option autoImplicit false
namespace AlgebraicPolynomials.point_direction_relation
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.point_direction_relation
theorem filtration_height_data : SiegelGeometryCoreHypotheses :=
  ⟨embedding_weight_hypotheses, lie_height_hypotheses_hold, core_data_1, BasicData.polynomial_relation_of_paired_core_1 ⟨⟩, BasicData.dependence_and_separation_of_paired_core ⟨⟩, BasicData.analytic_independence_of_paired_core_1 ⟨⟩, Sym_100.AnalyticCoordinates_1.exists_homogeneous_of_bounded_polynomial BasicRelations_2.homogeneous_system_of_integral_extension BasicRelations_2.exists_theta_mem_mul_with_smul_identity, o.en, A.analytic_bound_of_sum lie_height_hypotheses_hold, exponential_coordinate_list.analytic_action_of_algebraic_data embedding_weight_hypotheses,
    A.finite_weight_condition_of_height embedding_weight_hypotheses lie_height_hypotheses_hold, polynomial_condition_of_modular_matrix ⟨⟩, analytic_condition_of_modular_matrix ⟨⟩, modular_of_matrix_condition ⟨⟩, analytic_of_subgroup_domain ⟨⟩, analytic_polynomial_condition_of_subgroup_domain ⟨⟩, analytic_bound_of_subgroup ⟨⟩, analytic_polynomial_of_subgroup ⟨⟩, analytic_polynomial_of_subgroup_domain ⟨⟩, analytic_relation_of_subgroup_1 ⟨⟩, analytic_relation_of_subgroup ⟨⟩, analytic_relation_of_subgroup_domain ⟨⟩,
    modular_condition_of_subgroup_domain ⟨⟩, log_bound_of_subgroup_domain ⟨⟩, filtration_integrable_of_subgroup ⟨⟩, polynomial_relation_of_subgroup_1 ⟨⟩, submodule_of_subgroup_domain ⟨⟩, finite_matrix_bound_of_subgroup_domain ⟨⟩, matrix_index_of_subgroup_domain ⟨⟩, intermediate_field_criterion_of_subgroup_domain ⟨⟩, height_bound_of_subgroup_domain ⟨⟩, analytic_matrix_of_subgroup_domain ⟨⟩, intermediate_field_polynomial_of_domain ⟨⟩, field_valuation_of_subgroup_domain ⟨⟩,
    real_bound_of_subgroup_domain ⟨⟩, valuation_bound_of_subgroup_domain ⟨⟩⟩
theorem projection_sum_smul_eq_self {k : ℕ} (hk : 6 ≤ k) : ThetaLevelHypotheses k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := differentiable_function_integral_estimate.J.configuration_map_normalization (n := n) (by omega)
  exact AlgebraicPolynomials.projection_sum_smul_eq_self filtration_height_data ⟨f.good, f.multiadditive_extension, f.pair, f.as⟩ (valuation_cover_of_finite_family is_admissible_matrix.holds_for_admissible_forms.exists_complementary_rank_minor (BasicData.extension_of_admissible_forms ⟨⟩) f.good)
theorem exists_map_of_commuting_action {k : ℕ} (hk : 7 ≤ k) : NondegenerateThetaFrame k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact AlgebraicPolynomials.exists_map_of_commuting_action filtration_height_data (projection_sum_smul_eq_self (by omega)) (projection_sum_smul_eq_self (by omega))
theorem commutator_invariant_under_normalizer {k : ℕ} (hk : 8 ≤ k) (S : DerivationEmbeddingInvariance) (e : is_admissible_theta_system S) : theta_degree_condition_1 k S ∧ differential_coordinate_value k S :=
  AlgebraicPolynomials.commutator_invariant_under_normalizer filtration_height_data hk (projection_sum_smul_eq_self (by omega)) (differentiable_function_integral_estimate.J.inv_product_pos_and_le_inv_mul_pow differentiable_function_integral_estimate.J.subgroup_of_coordinate_polynomial differentiable_function_integral_estimate.J.polynomial_matrix_of_admissible) (differentiable_function_integral_estimate.J.hb differentiable_function_integral_estimate.J.polynomial_matrix_of_admissible)
    (fun _ _ l => differentiable_function_integral_estimate.L.correspondence_field_bound (BasicData.complex_span_extension ⟨⟩) (BasicData.finite_system_of_core ⟨⟩) differentiable_function_integral_estimate.J.number_field_polynomial_spec_2 (l.mono (by omega) le_rfl)) S
    (field_condition_of_admissible_theta ⟨⟩ S e) (field_condition_of_subgroup ⟨⟩ S) (field_condition_of_admissible_theta_1 ⟨⟩ S e) (o.complex_of_rooted_direction_system S e)
end AlgebraicPolynomials.point_direction_relation
