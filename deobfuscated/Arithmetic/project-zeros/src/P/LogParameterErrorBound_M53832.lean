module

public import P.RootAbsLeOfCoeffBound_M29811

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates

theorem log_parameter_error_bound {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε def_101 Θ M m S S' η' monodromy_comparison_condition A h_arg_1149 a : ℝ}
    (ht : 0 < t) (log_height_linear_family : 0 ≤ h) (hhk : 16 * h ≤ k * t) (h_ne_zero_1094 : 0 ≤ ϖ) (h_loc_19816 : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (congruent_one_pow : ε ≤ 1) (h_le_571 : 0 ≤ def_101) (h_arg_5391 : def_101 ≤ 1) (h_lt_154 : 0 < η) (h_le_3447 : η ≤ 1) (h_le_5806 : 1 ≤ Θ)
    (h_loc_15676 : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (h_loc_10017 : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (h_ne_zero_249 : 0 ≤ h_arg_1149)
    (harnack_imaginary_part : 1 ≤ a) (polynomial_differentiation : a ≤ 2) (complex_coordinates : 0 ≤ η')
    (hei_109 : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) *
      Real.sqrt M) ≤ η')
    (h_subset_119 : monodromy_comparison_condition ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + def_101) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + def_101) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (neg_three_quarters_lt_im : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (h_loc_22687 : S ≤ m * M)
    (h_loc_3952 : k * t * (S - S') / 2 ≤ A * h * h_arg_1149 + 2 * h * η * M) :
    Real.log a * monodromy_comparison_condition ≤ k * t * (A * h * h_arg_1149 * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101))) / 2 := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_11054 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_4286 : ϖ ≤ Real.sqrt ϖ := le_sqrt_of_le_one h_ne_zero_1094 h_loc_19816
  have height_one_of_maximal_1 : def_101 ≤ Real.sqrt def_101 := le_sqrt_of_le_one h_le_571 h_arg_5391
  have h_le_304 : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge h_lt_154 h_le_3447 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have h_loc_23530 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_lt_154.le _
  have h_loc_21426 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg def_101
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101 with h_arg_13479
  have h_loc_1940 : 0 ≤ E := by rw [h_arg_13479]; linarith
  have first_period_eq : (0 : ℝ) ≤ M := by linarith
  have h_loc_15991 := Real.sqrt_nonneg M
  have h_loc_10984 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt first_period_eq
  have h_le_3219 : 0 ≤ (ε + 2 * ϖ + def_101) * Real.sqrt M := mul_nonneg (by linarith) h_loc_15991
  have h_loc_22538 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ h_le_5806
  have h_le_6847 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) * Real.sqrt M := by
    apply mul_nonneg _ h_loc_15991
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)
    linarith
  have h_ne_zero_368 : 0 ≤ A * h * h_arg_1149 + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) log_height_linear_family) h_ne_zero_249
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) log_height_linear_family) h_lt_154.le) first_period_eq
    linarith
  have h_loc_2009 := comparison_threshold_bound hk ht.le h_le_3219 h_le_6847 complex_coordinates hei_109 h_subset_119 neg_three_quarters_lt_im hle h_loc_3952 h_ne_zero_368
  have h_le_7875 : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans h_loc_22687 (mul_le_mul_of_nonneg_right h_loc_10017 first_period_eq))
    rw [Real.sqrt_mul h_le_3767.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le h_le_5806) h_loc_15991)
  have h_loc_17808 : (ε + 2 * ϖ + def_101) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have ist_101 : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [h_arg_13479]; linarith) (by linarith)
    have ite_101 := mul_le_mul_of_nonneg_right h_loc_22538 h_loc_1940
    have ite_102 : ε + 2 * ϖ + def_101 + ε ≤ 2 * E := by rw [h_arg_13479]; linarith
    have fou_104 : ε + 2 * ϖ + def_101 + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) ≤
        3 * Θ ^ cN * E := by linarith
    have iterate_five_apply := mul_le_mul_of_nonneg_right fou_104 h_loc_15991
    linarith
  have h_le_1199 : ((ε + 2 * ϖ + def_101) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + def_101) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + def_101) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt first_period_eq]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + def_101 := by linarith
    have ist_101 : ε + 2 * ϖ + def_101 ≤ 4 := by linarith
    have ite_101 : ε + 2 * ϖ + def_101 ≤ 2 * E := by rw [h_arg_13479]; linarith
    have ite_102 := mul_le_mul_of_nonneg_left ist_101 i0
    have fou_104 : (ε + 2 * ϖ + def_101) ^ 2 ≤ 8 * E := by linarith
    have iterate_five_apply := mul_le_mul_of_nonneg_right fou_104 first_period_eq
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + def_101) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) * Real.sqrt M) +
      ((ε + 2 * ϖ + def_101) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have ist_101 := mul_le_mul h_le_7875 h_loc_17808 (add_nonneg h_le_3219 h_le_6847) (mul_nonneg h_le_3767.le h_loc_15991)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [h_loc_10984, ← pow_succ]; ring
    have ite_101 := mul_le_mul_of_nonneg_right (one_le_pow₀ h_le_5806 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg first_period_eq h_loc_1940)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have h_ne_zero_358 : 0 ≤ Real.log a := Real.log_nonneg harnack_imaginary_part
  have h_le_4435 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize h_loc_19712 : Real.sqrt S * ((ε + 2 * ϖ + def_101) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt def_101)) * Real.sqrt M) +
      ((ε + 2 * ϖ + def_101) * Real.sqrt M) ^ 2 / 2 = G at h_loc_2009 hG
  have hne_106 : 0 ≤ G := by
    rw [← h_loc_19712]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg h_le_3219 h_le_6847)) (div_nonneg (sq_nonneg _) (by norm_num))
  have h_le_6768 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left h_loc_2009 h_ne_zero_358
  have h_le_7639 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) log_height_linear_family) h_lt_154.le) first_period_eq
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg h_loc_11054.le h_le_7639) (mul_nonneg h_le_6768 hne_106)) h_le_4435
  have e1 : Real.log a * (k * t * (A * h * h_arg_1149 + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * h_arg_1149 * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have h_loc_24357 : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans h_le_304 (by rw [h_arg_13479]; linarith)) log_height_linear_family
  have mul_vec_eq_zero_of_det_ne_zero : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right h_loc_24357 first_period_eq
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg h_loc_1940 first_period_eq)
    linarith
  have determinant_product_equations_of_pos := mul_le_mul_of_nonneg_left hG h_le_6768
  have det_102 : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have spe_100 : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ h_le_5806
    linarith
  have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_left det_102 (mul_nonneg h_le_6768 (mul_nonneg first_period_eq h_loc_1940))
  have inv_seven_mem_valuation_subring := mul_le_mul_of_nonneg_left mul_vec_eq_zero_of_det_ne_zero h_loc_11054.le
  linarith

theorem log_weight_scale_bound {k : ℕ} (hk : 1 ≤ k) {tot_100 : ℕ} {t h M Θ w o hle_112 ε ϖ T V E : ℝ} (ht : 0 < t)
    (log_height_linear_family : 0 ≤ h) (hM1 : 1 ≤ M) (h_le_5806 : 1 ≤ Θ) (prime_condition_of_integral_matrix : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (h_le_1001 : 0 ≤ o) (prime_bound_le : 0 ≤ hle_112)
    (h_loc_8341 : o + 3 * hle_112 ≤ 4 * V) (h_lt_1271 : 20 / T ≤ 20 * V) (h_le_1118 : ε + 9 * ϖ ≤ 9 * E) (h_loc_1940 : 0 ≤ E)
    (polynomial_compatibility_6 : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ tot_100) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ tot_100 * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have first_period_eq : (0 : ℝ) ≤ M := by linarith
  have h_loc_15991 := Real.sqrt_nonneg M
  have h_loc_10984 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt first_period_eq
  have h_loc_3530 : Real.sqrt M ≤ M := sqrt_le_self_of_one_le hM1
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ Θ ^ tot_100 := one_le_pow₀ h_le_5806
  have h_loc_11054 : (0 : ℝ) ≤ k * t := by positivity
  have h_loc_10888 : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg log_height_linear_family hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have h_loc_4712 := mul_le_mul h_loc_3530 h_loc_8341 (by linarith) first_period_eq
  have ist_101 := mul_le_mul_of_nonneg_left h_loc_4712 h_loc_11054
  have ite_101 := mul_le_mul prime_condition_of_integral_matrix h_loc_3530 h_loc_15991 ht.le
  have ite_102 : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [h_loc_10984]
  have fou_104 : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have iterate_five_apply := mul_le_mul_of_nonneg_left fou_104 (mul_nonneg h_loc_11054 first_period_eq)
  have iterate_six_apply := mul_le_mul_of_nonneg_left h_loc_10888 first_period_eq
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * hle_112)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ tot_100) ≤ Θ ^ tot_100 := sqrt_le_self_of_one_le tangent_size_one_of_height_axioms
  have h_loc_1357 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have h_le_5376 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg first_period_eq (by linarith)
  have derivation_coordinate_eq_sum := mul_le_mul_of_nonneg_right hsq hnn
  have h_loc_8269 : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg first_period_eq (by have := mul_nonneg h_loc_11054 h_loc_1940; linarith)
  have deriv_eq_sub_base_value := mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms h_loc_8269
  linarith

theorem auxiliary_radius_error_bound {k : ℕ} (hk : 1 ≤ k) {c tot_100 : ℕ} {t Θ M R₀ L Y err valuation_specialization_of_integral_generator b w E sum_finite_place_le_height spanning_family_vanishing_criterion : ℝ} (ht : 0 < t)
    (h_le_3767 : 0 < Θ) (first_period_eq : 0 ≤ M) (hR₀ : 0 ≤ R₀) (h_lt_325 : 0 ≤ L) (h_mem_1528 : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / valuation_specialization_of_integral_generator ≤ w) (he₂ : err / (valuation_specialization_of_integral_generator * b) ≤ w) (h_mem_1178 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (h_loc_3705 : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ tot_100 * (M * (9 * (k * t * E) + 5 * t + sum_finite_place_le_height + 26 * spanning_family_vanishing_criterion)))
    (h_loc_1940 : 0 ≤ E) (h_loc_1357 : 0 ≤ sum_finite_place_le_height) (h_le_5376 : 0 ≤ spanning_family_vanishing_criterion) (h_loc_15676 : 10 ^ 8 * Θ ^ (tot_100 + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / valuation_specialization_of_integral_generator) + b) + 4 * R₀ * k ^ 2 * L * err / (valuation_specialization_of_integral_generator * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + sum_finite_place_le_height + spanning_family_vanishing_criterion))) := by
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_11054 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have group_module_condition_3 := quadratic_error_bound_3 hR₀ h_lt_325 h_mem_1528 hw0 he₁ he₂ h_mem_1178 hτ
  have h_loc_1006 : 4 * R₀ * k ^ 2 * L * err / (valuation_specialization_of_integral_generator * b) = 4 * R₀ * k ^ 2 * L * (err / (valuation_specialization_of_integral_generator * b)) := by ring
  have h_le_4795 : 0 ≤ (k : ℝ) * t * E := mul_nonneg h_loc_11054.le h_loc_1940
  have h_ne_zero_699 : 0 ≤ M * (k * t * E / 2 + t / 2 + sum_finite_place_le_height + spanning_family_vanishing_criterion) := mul_nonneg first_period_eq (by linarith)
  have map_zeta_ratio : 16560 * (M * (9 * (k * t * E) + 5 * t + sum_finite_place_le_height + 26 * spanning_family_vanishing_criterion)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + sum_finite_place_le_height + spanning_family_vanishing_criterion)) := by
    have := mul_nonneg first_period_eq h_le_4795
    have := mul_nonneg first_period_eq ht.le
    have := mul_nonneg first_period_eq h_loc_1357
    have := mul_nonneg first_period_eq h_le_5376
    linarith
  have h_le_3344 := mul_le_mul_of_nonneg_left map_zeta_ratio (pow_nonneg h_le_3767.le (tot_100 + 3))
  have h_loc_21546 := mul_le_mul_of_nonneg_right h_loc_15676 h_ne_zero_699
  have h_le_8379 := mul_le_mul_of_nonneg_left h_loc_3705
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) h_loc_11054.le) (pow_nonneg h_le_3767.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ tot_100 * (M * (9 * (k * t * E) + 5 * t + sum_finite_place_le_height + 26 * spanning_family_vanishing_criterion))) =
      k * t * (Θ ^ (tot_100 + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + sum_finite_place_le_height + 26 * spanning_family_vanishing_criterion)))) := by ring
  have h_loc_24762 := mul_le_mul_of_nonneg_left h_le_3344 h_loc_11054.le
  have h_loc_1067 := mul_le_mul_of_nonneg_left h_loc_21546 h_loc_11054.le
  have assemble_modular_levels : (k : ℝ) * t * (Θ ^ (tot_100 + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + sum_finite_place_le_height + spanning_family_vanishing_criterion)))) =
      k * t * (10 ^ 8 * Θ ^ (tot_100 + 3) * (M * (k * t * E / 2 + t / 2 + sum_finite_place_le_height + spanning_family_vanishing_criterion))) := by ring
  rw [h_loc_1006]
  linarith only [group_module_condition_3, eA, h_le_8379, eB, h_loc_24762, assemble_modular_levels, h_loc_1067]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound.RealLogEstimates
