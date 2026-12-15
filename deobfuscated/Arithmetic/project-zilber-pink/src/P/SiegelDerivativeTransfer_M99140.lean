import P.PolarizedPeriodTransport_M58340
import P.MultiplierOne_M55651
import P.ExistsCoordinateSliceDegreeLtThree_M21636
import P.ExistsSectionDerivativeMatrix_M77774

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (GermExpressionBound g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem polynomial_condition_of_general_position (H : WeightedAutomorphyFactor) (st : polynomial_degree_condition_73) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (core_condition_22 : analytic_continuity_condition_1) (evr_100 : vector_submodule_of_matrix) (hb : admissible_weight) (general_position_polynomial_transform : polynomial_differential_condition_6) : weighted_automorphy_polynomial_condition H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := integer_index_set.extended_automorphy_of_polynomial_condition H st exists_rational_intertwiner_of_weight_vanishing evr_100 general_position_polynomial_transform G (hb g _ M c 𝒯 G) D (Γ := Γ) (extended_automorphy_subgroup := extended_automorphy_subgroup H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using exists_germ_in_orbit (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := complex_transform_relation H general_position_polynomial_transform a hp
  have m := (theta_data_roundtrip H general_position_polynomial_transform hp).1
  exact (vanishes_iff_of_homogeneous_elimination hh ((exists_arithmetic_translate H core_condition_22 D (H.aeval_mem_valuation_subring_2 a.1.1 m) (theta_data_roundtrip H general_position_polynomial_transform x).1).2 ⟨1, one_mem _, t, by
    rw [scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, k, arithmetic_action_add_translation H a.1.1 m]⟩)).symm

theorem siegel_derivative_transfer (pair_eq_code_of_equality : SiegelCoordinateHypotheses) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) (number_field_polynomial_data_2 : upper_half_plane_action_laws) (core_condition_22 : analytic_continuity_condition_1) (linear_independence_eq : analytic_continuity_condition_11) (analytic_compatibility : analytic_continuation_condition_5) (number_field_eq : analytic_continuation_condition_40)
    (exponent_condition : annihilator_continuity_condition) (tr : analytic_derivative_condition_23) (evr_100 : vector_submodule_of_matrix) (go : analytic_number_field_condition_1) (hb : admissible_weight) (mu' : matrix_submodule_hypothesis) (period_lattice_transform : valuation_family_scalar_condition) (al : integral_matrix_spec_and_dimension_formula) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) : height_comparison_of_box_parametrization :=
  have H : WeightedAutomorphyFactor := ⟨pair_eq_code_of_equality.matrix_nondegenerate, pair_eq_code_of_equality.binary_map_property_1, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩
  polynomial_condition_of_differential_bounds H (differential_condition_of_nondegenerate pair_eq_code_of_equality.matrix_nondegenerate) core_condition_22 pair_eq_code_of_equality linear_independence_eq tr evr_100 go hb mu' period_lattice_transform al symplectic_comparison_of_auxiliary_bounds (analytic_reduction_of_span_bounds pair_eq_code_of_equality m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22 linear_independence_eq analytic_compatibility number_field_eq exponent_condition evr_100 hb)
    (polynomial_condition_of_general_position H pair_eq_code_of_equality.siegel_coordinate_condition pair_eq_code_of_equality.siegel_matrix_condition core_condition_22 evr_100 hb (differential_condition_of_nondegenerate pair_eq_code_of_equality.matrix_nondegenerate))

end is_admissible_matrix.subfield_descent
