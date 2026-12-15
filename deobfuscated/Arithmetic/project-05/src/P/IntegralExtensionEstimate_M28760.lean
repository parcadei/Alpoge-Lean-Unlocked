import P.LogNormLowerBound_M37230
import P.FgAdjoinAndIsTranscendenceBasis_M11848
import P.PadicInvNormLeOfDvd_M01568
import P.ExistsNonzeroIdealElementLePlaceBounds_M97386
import P.DivisionParametersOfSqLt_M82907
import P.ExistsSmallPrincipalMultiple_M79669
import P.ExistsIntegerOfPowerBasisExistsRoot_M17388

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F

theorem field_bound_of_combined_estimates (h_arg_7626 : exists_shifted_fraction_prime_power_window) (lattice_period_condition_holds : prime_power_window_vanishing) (hB : log_norm_lower_bound) (hN : log_norm_arithmetic_evaluation_condition)
    (hL : log_norm_number_field_degree_condition) (hA : log_norm_number_field_coefficient_condition) : is_field_bound combined_polynomial_bound_1 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 h_loc_16179 a b hb hab h_loc_15676
  subst hd
  obtain ⟨R, hR⟩ := h_arg_7626 F q r G B a b hq hr hG hsq hB0 h_loc_16179 hb hab
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156⟩ := hB F q r G B a b R hq hr hB0 hR h_loc_15676
  obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := hN F q r G B a b R hq hr hB0 hR h_loc_15676
  refine ⟨AbcStatement_1.ht ((a : F) / b), R.gram_form_eq_quadratic_of_sum G, R.exponent_1, R.integral_height_bound_1, R.integer_weight_4, R.shifted_fraction_eval G,
    log_residue_norm (R.value_1 G) / finrank ℚ F, R.derivation_minor_term G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) := by
    have : (1 : ℝ) ≤ number_field_log_bound F := one_le_number_field_log_bound_1 F
    positivity
  exact {
    rel := lattice_period_condition_holds F q r K' G B a b R hR
    exists_homogeneous_substitution := hR.exists_homogeneous_substitution
    coeff := h1
    scaled_ball_mean_le_integral := ⟨R.three_pow_degree_threshold_sum, R.source_polynomial, R.target_polynomial, rfl, hR.scaled_ball_mean_le_integral⟩
    ne := ⟨hR.parameters_ne_zero.1, hR.parameters_ne_zero.2.1, hR.parameters_ne_zero.2.2.1, h7, abv_100⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, h_loc_15676⟩
    point := ⟨h_loc_9582, h_loc_102⟩
    norm_a := hlo_156
    mean := ⟨n1, power_growth_estimate_of_le_pow⟩
    beta := polynomial_bound_by_sixth_power
    core := eight_mul_sq_le_add_three_cube
    lead := hL F q r K' G B a b R hq hr hB0 hR h_loc_15676
    all := hA F q r K' G B a b R hq hr hB0 hR h_loc_15676 }

theorem integral_extension_estimate (h_loc_4793 : polynomial_field_condition) (hPL : height_div_sub_le_log_max) (hSC : has_common_zero_2)
    (hSA : binary_form_shear_laws) (analytic_condition_12 : squarefree_polynomial_transform) (h_loc_21030 : specialized_integral_coeff_bound) (h_le_7493 : bounded_bezout_for_bivariate_specialization) (hTS : homogeneous_ratio_invariance)
    (h_arg_7651 : binary_eval_shear_invariance) (h_loc_17169 : polynomial_inverse_criterion) (h_loc_12389 : has_smooth_point) (h_le_6571 : polynomial_height_condition_2)
    (h_loc_11712 : exists_controlled_fraction) (hRE : exists_auxiliary_arithmetic_data) (lattice_period_condition_holds : prime_power_window_vanishing) (hB : log_norm_lower_bound) (hN : root_height_upper_bound)
    (hL : log_norm_lower_bound_1) (hA : auxiliary_coeff_height_bound) : is_field_bound combined_polynomial_bound_1 :=
  field_bound_of_combined_estimates
    (hRE (h_loc_11712 h_loc_4793 hPL hSC hSA h_loc_21030 integral_extension_condition_holds_2) h_le_7493 hSA analytic_condition_12 hTS h_arg_7651 h_loc_17169 h_loc_12389 (split_of_adjoint_spectral_condition multivariate_polynomial_condition_holds_2 exists_nonzero_ideal_element_le_place_bounds integral_extension_condition_holds_2) exists_integer_of_power_basis_exists_root)
    lattice_period_condition_holds hB (hN h_le_6571 integral_extension_condition_holds_2) (hL integral_extension_condition_holds_2) (hA h_le_6571 integral_extension_condition_holds_2)

end w_arith.ridout_form_condition
