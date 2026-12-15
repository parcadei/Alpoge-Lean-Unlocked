module
public import P.ModularResidueValue_M31420

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

theorem weierstrass_of_dedekind_conditions (h_loc_24298 : selected_levels_weight_existence) (h_arg_8610 : local_number_field_valuation_condition) (hMod : weierstrass_character_condition_1)
    (h_loc_21587 : elliptic_local_condition_2) (h_arg_13648 : nonarchimedean_modular_form_bound) (h_arg_4026 : modular_form_conjugation_condition) (h_arg_3922 : elliptic_reduction_condition_2)
    (h_arg_6349 : weierstrass_reduction_hypothesis_3) (h_arg_13029 : dedekind_weierstrass_condition_14) (h_arg_4934 : dedekind_weierstrass_condition)
    (h_arg_8988 : modular_period_condition) (h_arg_13346 : torsion_reduction_condition) (h_loc_24474 : integral_weierstrass_model) (h_loc_11661 : elliptic_extension_condition_1)
    (h_arg_6558 : weierstrass_uniformity_condition) (h_arg_13630 : weierstrass_reduction_condition) (h_arg_10025 : weierstrass_dedekind_criterion)
    (h_arg_3568 : weierstrass_reduction_of_modular_torsion) (h_loc_14840 : torsion_orbit_condition) (h_arg_4992 : global_weierstrass_of_local_discriminant)
    (h_loc_13955 : modular_form_estimates) (h_arg_8501 : serre_uniformity_4) (h_loc_10724 : serre_uniformity_question_3) (h_arg_1597 : torsion_basis_product_formula)
    (h_arg_6990 : serre_uniformity_question_1) (h_arg_3259 : serre_uniformity_statement) :
    global_weierstrass_condition ∧ dedekind_elliptic_condition ∧ weierstrass_prime_bound_of_discriminant := by
  have h_loc_24229 := h_arg_13648 h_loc_21587
  have h_loc_10904 := h_arg_13029 h_arg_4026 h_arg_3922 hMod h_arg_6990 h_arg_1597
  have filtered_interpolant := h_arg_13346 (h_arg_8988 h_arg_4934) hMod h_loc_24229
  have h_loc_14932 := h_loc_24474 h_arg_8501 h_arg_3259 h_arg_1597 h_loc_10904 h_loc_24298 h_arg_8610 h_arg_6349
  have h_loc_16694 := h_arg_10025 h_loc_11661 h_arg_6558 h_arg_13630
  have h_loc_10806 := h_arg_3568 h_loc_24298 h_arg_8610 hMod h_loc_24229 h_arg_4026 h_arg_6349 h_loc_10904 filtered_interpolant h_loc_14932 h_loc_16694
  have h_loc_12389 := h_arg_4992 h_loc_10806 (h_loc_14840 h_loc_10724 h_arg_1597 h_arg_3259 h_loc_10904 h_loc_24298 h_arg_8610 h_arg_6349)
  exact ⟨h_loc_12389, h_loc_13955 h_loc_12389⟩

end w_arith.Variants_1.is_surjective_mod_prime
