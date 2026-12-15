import P.ExistsAdjoinCoeffsOfValuationCover_M62355
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.EtaleSolution_M12200
import P.IntermediateFieldOfAutomorphicNorm_M86302
import P.NumberFieldBoundOfReduction_M21130
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open has_prescribed_valuation_exponents (definable_coordinate_bounds finite_coordinate_estimates)
variable {p n : ℕ} {δ : transform_compatible n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) (grp : integral_prime_condition) (red : prime_integral_condition) (rat : siegel_generator_step_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_fiber_sum_ge_div : prime_integrality_condition_3) (split_frame_polynomial_bound : uniform_power_mem_transform_set)
include pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102 grp red rat exists_bounded_degree_coefficients exists_fiber_sum_ge_div split_frame_polynomial_bound
theorem nat_bound_of_generators (cn : PolynomialMethods.IntegralPolynomial_7.intermediate_field_valuation_extension_property) (permuted_coordinate_valuation_gap : PolynomialMethods.IntegralPolynomial_7.prime_polynomial_condition) (exists_generators_and_derivations : exists_compatible_level_operators) : root_coroot_sequence_criterion :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, exists_basis_with_inverse_coordinates⟩ := red D C g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, exists_rat_of_ad_cube⟩ := rat D C g s
  obtain ⟨integer_ring_criterion_of_saturation, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g s
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, fin⟩ := intermediate_field_of_automorphic_norm grp red rat exists_bounded_degree_coefficients D C g s
  obtain ⟨valuation_extension_of_approximation, order_dvd_two_pow, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 3 < p) => cn D C p e (by omega) c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds (grp' p e eg (by omega))
    (exists_basis_with_inverse_coordinates p e eg (by omega)) (exists_rat_of_ad_cube p e eg (by omega)) (exists_fiber_sum_ge_div p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 2 * integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector evr_100 blm_100 =>
    permuted_coordinate_valuation_gap D C p e (by omega) _ c1 c2 valuation_extension_of_approximation (exists_generators_and_derivations D _ s g.exi_138).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (exists_basis_with_inverse_coordinates p e eg (by omega)) order_dvd_two_pow
      (split_frame_polynomial_bound p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector evr_100 blm_100 _ (by omega)⟩
theorem intermediate_field_of_generators (cn : PolynomialMethods.IntegralPolynomial_7.intermediate_field_valuation_extension_property) (permuted_coordinate_valuation_gap : PolynomialMethods.IntegralPolynomial_7.local_comparison_at_prime_power) (exists_generators_and_derivations : exists_compatible_level_operators) : finite_extension_condition :=
  fun r₀ c₁ tendsto_inv_pow_at_top_zero _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, exists_basis_with_inverse_coordinates⟩ := red D C g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, exists_rat_of_ad_cube⟩ := rat D C g s
  obtain ⟨integer_ring_criterion_of_saturation, -, exists_fiber_sum_ge_div⟩ := exists_fiber_sum_ge_div D C g s
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, fin⟩ := intermediate_field_of_automorphic_norm grp red rat exists_bounded_degree_coefficients D C g s
  obtain ⟨valuation_extension_of_approximation, order_dvd_two_pow, split_frame_polynomial_bound⟩ := split_frame_polynomial_bound D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 3 < p) => cn D C p e (by omega) c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds (grp' p e eg (by omega))
    (exists_basis_with_inverse_coordinates p e eg (by omega)) (exists_rat_of_ad_cube p e eg (by omega)) (exists_fiber_sum_ge_div p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : PolynomialMethods.Y.determinant_product_equations (PolynomialMethods.Y.WeightedIrreducibilityBounds D.n) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun z : ℕ => PolynomialMethods.IntegralPolynomial_7.coordinate_subspace D.n (PolynomialMethods.IntegralPolynomial_7.local_number_field_estimate D.n) = z :=
    .intro _ (b := by unfold PolynomialMethods.IntegralPolynomial_7.coordinate_subspace PolynomialMethods.IntegralPolynomial_7.le_iterate_succ_of_le_cube PolynomialMethods.IntegralPolynomial_7.relation_idempotent_presentation PolynomialMethods.IntegralPolynomial_7.local_number_field_estimate PolynomialMethods.stable_under_bounded_equations.K; infer_instance) rfl
  exact ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + 3 + (c₁ + (1 + (2 * integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    permuted_coordinate_valuation_gap D C p e (by omega) _ c2 valuation_extension_of_approximation r₀ c₁ _ (exists_generators_and_derivations D _ s g.exi_138).1 (k p e eg (by omega)) (exists_basis_with_inverse_coordinates p e eg (by omega)) (split_frame_polynomial_bound p e eg (by omega)) tendsto_inv_pow_at_top_zero
      (hz ▸ Nat.le_add_left _ _)⟩
end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
