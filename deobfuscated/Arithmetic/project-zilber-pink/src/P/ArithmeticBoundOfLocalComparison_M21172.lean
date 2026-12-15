import P.PointedSubmoduleFiniteness_M89640
import P.ModuleConditionOfExtension_M84024
import P.NumberFieldRealizationOfMatrixHeight_M32494
import P.CorrespondenceGrowthBase_M52987
import P.SpecialLinearDimensionBound_M53724
import P.NumberFieldOfOrbitData_M94841
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open SiegelGeometry is_admissible_matrix.galois_equivariant_correspondence_growth is_admissible_matrix.complex_span_of_rational_vectors
theorem integer_bound_of_extension (E : Ext) (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) (eventually_residue_span_bound : norm_bound_galois_field_condition) (nz : number_field_galois_condition_1) : trace_exponential_degree_and_height_bounds := ArithmeticMatrixTheory.integral_module_of_pointed_algebra nz E h0 h1 eventually_residue_span_bound (submodule_bound_of_coefficient_norm E.fr.coefficient_norm_4)
theorem number_field_bound_of_nonzero (E : Ext) (algebra_identity_eq_1 : annihilator_analytic_extension_condition) (card_budget_le : analytic_continuation_condition_4) (g2 : polynomial_atlas_evaluation_condition) (h0 : integral_differential_tensor_lattice) (h1 : intermediate_field_relation_hypothesis) (eventually_residue_span_bound : norm_bound_galois_field_condition) (nz : number_field_galois_condition_1) : polynomial_lift_relation_bound :=
  have derivative_transformed_section := complex_matrix_submodule_result E card_budget_le matrix_field_valuation_result subobject_ultraproduct_of_matrix_identities
  galois_estimate_of_modular_bounds E g2 h0 (field_bound_of_analytic_extension E card_budget_le (field_bound_of_power_basis special_linear_dimension_bound E)) (field_bound_of_matrix_estimates E integer_field_condition (submodule_bound_of_coefficient_norm E.fr.coefficient_norm_4) (matrix_bound_of_power_basis special_linear_dimension_bound E) (ArithmeticMatrixTheory.matrix_submodule_condition_6 E)) derivative_transformed_section
    (number_field_realization_of_matrix_height algebra_identity_eq_1 card_budget_le E group_height_estimate derivative_transformed_section) (ArithmeticMatrixTheory.module_condition_of_extension E h0 h1 eventually_residue_span_bound) (HomogeneousFieldForms.modular_bound_of_integral_extension E h0 h1 integer_field_condition derivative_transformed_section (integer_bound_of_extension E h0 h1 eventually_residue_span_bound nz))
    (matrix_submodule_property_3 E algebra_identity_eq_1 card_budget_le subobject_ultraproduct_of_matrix_identities derivative_transformed_section)
theorem arithmetic_bound_of_local_comparison (E : Ext) (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) (exists_integral_lift_of_integer : witt_weighted_submodule_membership_condition) (card_budget_le : analytic_continuation_condition_4) (rc : uniform_lift_of_level_without_equivariance) (pow_100 : height_alternative_or_witt_coordinate_bound) (d1 : bounded_period_of_witt_coordinate_bound) (d2 : polynomial_lift_relation_bound)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → Lw g M)
    (local_orbit_comparison : ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ r R, differentiable_function_integral_estimate.rep_top_eq_smul g r M R → uniform_level_bound g r M (PolynomialMatrix_4.E j R)) : differentiable_function_integral_estimate.square_corner_number_field_condition := by
  intro g M lv r R exists_common_period_mod_ideal
  have hM : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R := le_trans (Nat.le_add_left _ g) ((PolynomialMatrix_4.le_expansion 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans exists_common_period_mod_ideal.2
  have la : ∀ a ≤ g, differentiable_function_integral_estimate.Ari_100 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.bound_mono_right 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, h⟩ := valuation_bound_of_galois_estimates E h0 wt exists_integral_lift_of_integer card_budget_le rc pow_100 d1 d2 (hR.E 55) (PolynomialMatrix_4.exists_alg_hom_of_relations _ ((Nat.le_add_left r g).trans exists_common_period_mod_ideal.2))
    (PolynomialMatrix_4.exists_alg_hom_of_relations _ hM) g (PolynomialMatrix_4.exists_alg_hom_of_relations _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => local_orbit_comparison a M (la a ha) r R
      ⟨exists_common_period_mod_ideal.1, (Nat.add_le_add_right ha r).trans exists_common_period_mod_ideal.2⟩ m n R₀ x ((PolynomialMatrix_4.exp_bound_mono hj R).trans y)⟩
  rw [PolynomialMatrix_4.exp_iterate_add] at eval_eq_zero_of_aeval_eq_zero_of_indep h
  have b : PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images (198 * (g + 1)) (PolynomialMatrix_4.E (71 + 55) R) ≤ PolynomialMatrix_4.E 128 R := by
    have := PolynomialMatrix_4.iterated_finite_family_bound (n := 2 * (g + 1)) (hR.E 126) (PolynomialMatrix_4.con_101 (k := 125) hR (by repeat' first | (apply PolynomialMatrix_4.Le.relation_term_value; with_reducible assumption) | (apply PolynomialMatrix_4.Le.le_of_index_le; with_reducible assumption; decide) | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.Le.le_card_fin | apply PolynomialMatrix_4.Le.le_card_sum | apply PolynomialMatrix_4.Le.le_card_prod | apply PolynomialMatrix_4.Le.le_card_option | apply PolynomialMatrix_4.Le.le_card_subtype | apply PolynomialMatrix_4.Le.le_card_fun)))
    rwa [PolynomialMatrix_4.exp_iterate_add, ← mul_assoc] at this
  refine ⟨c, PolynomialMatrix_4.up (eval_eq_zero_of_aeval_eq_zero_of_indep.trans b), fun A A2 R' l1 exists_square_decomposition_of_quartic 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, add_le_of_power_bounds, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => differential_height_data_mono w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => differential_height_data_mono w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => bounded_period_mono w (add_le_of_power_bounds.trans ?_)⟩
  have x1 := b.trans (PolynomialMatrix_4.bound_mono_right 128 l1)
  have deformed_anticommutator := Nat.ceil_le.2 exists_square_decomposition_of_quartic
  have := PolynomialMatrix_4.bound_mono_right 31 (PolynomialMatrix_4.con_101 (k := 128) (hR.mono l1) ((PolynomialMatrix_4.Le.measure_singleton_eq_zero x1).add (PolynomialMatrix_4.Le.relation_term_value deformed_anticommutator)))
  rw [PolynomialMatrix_4.exp_iterate_add] at this
  exact PolynomialMatrix_4.up this
end is_admissible_matrix.PointedDifferentialAlgebra
