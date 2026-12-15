import P.ExistsBoundedGeneratingSystem_M25714
import P.ScalarExtensionValuationProperty_M28964
import P.ExistsUniformFixedSpaceBounds_M34946
import P.ScaledRatioMemValuationSubring_M82607
import P.PolynomialConditionOfAdjointRelation_M74797

set_option autoImplicit false
namespace PolynomialMatrix_4.J
open SiegelGeometry PairedCoreConstructions

theorem exists_eq_of_mixed_moments : P.analytic_polynomial_data_condition := P.M.analytic_polynomial_bound_of_norm_estimate (siegel_bound_of_paired_core_1 ⟨⟩)
theorem mem_witness_subsets_iff (g M : ℕ) (hM : 0 < M) (T : Finset (FiniteRelationWitnesses g M)) : T ∈ relation_witness_subsets g M ↔ weighted_degree_sequence_condition.finite_witness_condition T :=
  mem_relation_witness_subsets_iff.trans (SchemeSetting_1.finite_witness_iff hM T)
theorem height_comparison_of_auxiliary_hypotheses : exponential_parameter_transfer := analytic_bound_of_joint_filtration polynomial_matrix_conditions.2.2.2.2.2.1 finite_place_chordal_distance_properties.polynomial_matrix_module_theorem

structure FiniteSystemHypotheses : Prop where
  top : polynomial_filtration_condition_2
  good : analytic_number_field_condition_1
  analytic_of_ideal_and_list : P.ratio_multiplier_analytic_polynomial_condition
  aev_100 : P.analytic_polynomial_bound_of_conditions
  is_algebraic_of_countable_orbit_1 : P.analytic_mv_polynomial_condition_1
  arithmetic_analytic_property : P.number_field_bound_of_analytic_polynomial_bound
  lie_102 : intermediate_field_valuation_extension_property
  finite_matrix_subspace_property : analytic_height_condition_2
  cut : Q.polynomial_analytic_condition
  eqn : Q.polynomial_condition_of_adjoint_relation

theorem polynomial_system_of_valuation_bounds (o : FiniteSystemHypotheses) : residue_model_polynomial_vector_condition :=
  have c := P.scaled_ratio_mem_valuation_subring exists_eq_of_mixed_moments
  o.top o.good projective_image_growth polynomial_matrix_analytic_property
    (o.arithmetic_analytic_property exists_eq_of_mixed_moments o.analytic_of_ideal_and_list (o.aev_100 exists_eq_of_mixed_moments c o.analytic_of_ideal_and_list (P.analytic_polynomial_of_matrix_bounds_1 exists_eq_of_mixed_moments c P.analytic_polynomial_condition_holds_4 o.analytic_of_ideal_and_list)) (o.is_algebraic_of_countable_orbit_1 exists_eq_of_mixed_moments c o.analytic_of_ideal_and_list)) polynomial_matrix_differentiability o.lie_102
    (finite_place_chordal_distance_properties.analytic_condition_of_frame exists_bounded_generating_system o.finite_matrix_subspace_property) (o.eqn (weighted_degree_of_paired_core_1 ⟨⟩) o.cut) height_comparison_of_auxiliary_hypotheses (finite_place_chordal_distance_properties.analytic_number_field_of_frame exists_bounded_generating_system)

end PolynomialMatrix_4.J
