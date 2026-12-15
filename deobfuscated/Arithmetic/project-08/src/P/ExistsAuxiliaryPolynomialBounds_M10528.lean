module
public import P.LargePrimeWeierstrassExclusion_M63409
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 zilber_pink_conjecture_1

theorem weierstrass_estimate_of_character_bounds (hκ : selected_levels_weight_existence) (hρ : local_number_field_valuation_condition) (hM : weierstrass_character_condition_1)
    (hL : elliptic_local_condition_2) (hI : nonarchimedean_modular_form_bound) (hC : modular_form_conjugation_condition) (hT : elliptic_reduction_condition_2)
    (hE : weierstrass_reduction_hypothesis_3) (hG : dedekind_weierstrass_condition_14) (hχ : dedekind_weierstrass_condition) (hV : modular_period_condition)
    (hF : torsion_reduction_condition) (hP : integral_weierstrass_model) (hB : elliptic_extension_condition_1) (hW : weierstrass_uniformity_condition)
    (hU : weierstrass_reduction_condition) (hA : weierstrass_dedekind_criterion) (hθ : weierstrass_reduction_of_modular_torsion) (hN : torsion_orbit_condition)
    (hR : global_weierstrass_of_local_discriminant) (loop : serre_uniformity_4) (change : serre_uniformity_statement) (basis : torsion_basis_product_formula)
    (group : serre_uniformity_question_1) (ratio : serre_uniformity_question_3) : elliptic_reduction_condition_5 ∧ global_weierstrass_condition :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem weierstrass_estimate_of_stable_torsion_basis (hS : exists_galois_stable_torsion_basis) (hM : elliptic_field_condition_of_szpiro_and_serre) (hN : exceptional_prime_excludes_full_sl_image)
    (hE : prime_bound_of_weierstrass_height) (hI : elliptic_height_condition) (hΛ : weierstrass_root_translation_condition) (hH : weierstrass_field_condition_1)
    (hC : elliptic_height_bound_1) (hD : elliptic_degree_bound) (hV : elliptic_torsion_bound) (hR : root_translation_condition)
    (hF : elliptic_uniformity_of_root_translation) (hP : weierstrass_derivative_polynomial) (blo_104 : weierstrass_arithmetic_principle) (hL : prime_bound_of_period_data)
    (strip : analytic_strip_sampling_bound) (scaled_ball_mean_le_integral : analytic_pointwise_lower_bound) (h_arg_599 : exists_weierstrass_factorization) (box : small_integer_linear_forms)
    (hA : weierstrass_point_condition) (zero : reduction_elimination_condition) (eventually_norm_sub_fderiv_le_second_variable : sharp_szpiro_conjecture_4) (short : sharp_szpiro_conjecture)
    (group : serre_uniformity_question_1) (basis : torsion_basis_product_formula) (dichotomy : serre_uniformity_question_2)
    (dickson : prime_to_char_gl_two_subgroup_dichotomy) : explicit_weierstrass_prime_bounds :=
  have hd := hD group short hH hI (hC eventually_norm_sub_fderiv_le_second_variable group short hΛ hH)
  hE (hM eventually_norm_sub_fderiv_le_second_variable group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (blo_104 hP hd) (hA strip scaled_ball_mean_le_integral (h_arg_599 hΛ) box) zero) hN

theorem exists_auxiliary_polynomial_bounds (hS : elliptic_number_field_condition) (hI : large_prime_weierstrass_exclusion)
    (hF : torsion_condition_of_mod_prime_surjectivity) (hE : explicit_weierstrass_prime_bounds) (A : ℕ → ℕ) (hA : ∀ d, EtaleSolution d (1 / 100) (A d)) :
    curve_bound_condition (fun d D => weierstrass_degree_bound (10 ^ 700) 120 d (A d) D) ∧
      uniform_level_bound_2 (weierstrass_degree_bound (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end Corollaries_1
