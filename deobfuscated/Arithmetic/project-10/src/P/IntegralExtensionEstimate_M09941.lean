import P.ShiftedPolynomialRelations_M83255
import P.FgAdjoinAndIsTranscendenceBasis_M11848

namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm

theorem number_field_degree_bound_1 : ideal_norm_condition_27 := fun F _ _ => w_arith.translated_modular_norm.one_le_number_field_log_bound_1 F

theorem five_le_ideal_complexity_bound (d r : ℕ) : (5 : ℝ) ≤ ideal_complexity_bound d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ ideal_complexity_bound d r := by
    simp only [ideal_complexity_bound, integral_degree_bound_5]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem ideal_complexity_is_field_bound (h_le_986 : ideal_norm_condition_27) (h_le_2249 : Bounded_1) (h_arg_1398 : invariant_pair_family) : is_field_bound ideal_complexity_bound := by
  intro F _ _ d r hd hr δ x prime_bound_le hδ1 _ _ weight_difference_bound h_loc_15676
  subst hd
  have hl : 1 ≤ number_field_log_bound F := h_le_986 F
  have h5 : (5 : ℝ) ≤ ideal_complexity_bound (finrank ℚ F) r * number_field_log_bound F :=
    le_trans (five_le_ideal_complexity_bound _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, h_loc_24386, hX1, h_loc_6197, h_loc_23044, h_loc_9987⟩ := h_le_2249 F x δ prime_bound_le.le hδ1 weight_difference_bound (le_trans h5 h_loc_15676)
  obtain ⟨z, hz⟩ := h_arg_1398 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X h_loc_24386 hX1 h_loc_6197 h_loc_9987 (le_trans h_loc_15676 h_loc_23044)
  exact ⟨AbcStatement_1.ht X, z, h_loc_23044, hz⟩

theorem field_estimate_of_upper_lower_bounds (lattice_period_condition_holds : prime_power_window_vanishing) (hU : arithmetic_degree_condition_13) (hL : arithmetic_height_condition_3) : arithmetic_evaluation_condition_3 := by
  intro F _ _ r hr δ X R h_loc_13832 hg h_loc_15676
  obtain ⟨szp_100, h_arg_9198, hunit, h_loc_18716⟩ := hU F r hr X R h_loc_13832 h_loc_15676
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R h_loc_13832 hg h_loc_15676
  exact ⟨lattice_period_condition_holds F r R, ⟨hc, hm⟩, szp_100, h_arg_9198, hunit, h_loc_18716, hnc, hlo, hhi⟩

theorem invariant_pairs_of_field_estimate (hR : exists_shifted_fraction_prime_power_window) (hS : arithmetic_evaluation_condition_3) : invariant_pair_family := by
  intro F _ _ r hr δ X h_loc_24386 hX1 h_loc_6197 hg h_loc_15676
  obtain ⟨R, h_loc_13832⟩ := hR F r hr X h_loc_24386 hX1 h_loc_6197
  exact ⟨integral_presentation_values R, hS F r hr δ X R h_loc_13832 hg h_loc_15676⟩

theorem integral_extension_estimate (h_loc_25219 : arithmetic_point_stability) (hMk : number_field_ideal_condition_3) (h_loc_9366 : ideal_norm_condition_42) (h_loc_12389 : differential_exactness_dedekind_property)
    (hSo : place_mv_polynomial_condition) (h_mem_1702 : ideal_norm_and_size_estimates) (hHL : UniformBoxBounds) (hPN : logarithmic_radical_map_le) (h_loc_13446 : ideal_class_bound) (lattice_period_condition_holds : prime_power_window_vanishing)
    (h_loc_14008 : ideal_index_condition_5) (h_le_2249 : ideal_height_condition_10) (h_loc_4793 : integral_fraction_bounds_of_ideal_norm) (hSp : adjoint_spectral_of_integral_extension) (h_loc_17169 : ideal_factorization_condition_26)
    (h_arg_7626 : arithmetic_coefficient_condition_2) (hSU : arithmetic_specialization_condition_6) (special_linear : number_field_polynomial_condition_225) : is_field_bound ideal_complexity_bound :=
  ideal_complexity_is_field_bound number_field_degree_bound_1 (h_le_2249 (h_loc_14008 hHL) hPN h_loc_13446)
    (invariant_pairs_of_field_estimate (h_arg_7626 (h_loc_4793 hMk h_loc_9366 h_loc_25219) h_loc_12389 (hSp hSo hMk h_loc_25219) (h_loc_17169 hMk h_loc_25219) h_mem_1702) (field_estimate_of_upper_lower_bounds lattice_period_condition_holds (hSU h_loc_25219) (special_linear h_loc_25219)))

end w_arith.F
