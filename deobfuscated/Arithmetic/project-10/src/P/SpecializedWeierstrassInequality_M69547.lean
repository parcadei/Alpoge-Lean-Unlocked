module
public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real

theorem one_le_of_natural_inequality {ε : ℝ} {K : ℕ} (h : NaturalInequalityAt_1 ε K) : (1 : ℝ) ≤ K := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h2 := h 1 1 2 one_pos one_pos (Nat.coprime_one_left 1) rfl
    rw [hK] at h2
    norm_num at h2
  · exact_mod_cast hK

theorem specialized_weierstrass_inequality (hInt : szpiro_pairing_condition) (h_loc_3168 : uniform_error_of_szpiro_bound) {K : ℕ → ℕ}
    (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) : szpiro_pair_power_inequality (1 / 50) (K 49) := by
  have h_le_2584 : NaturalInequalityAt_1 (1 / 50) (K 49) := by
    have := hK 49
    norm_num at this ⊢
    exact this
  exact h_loc_3168 _ _ (by norm_num) (by norm_num) (one_le_of_natural_inequality h_le_2584) (hInt _ _ h_le_2584)

theorem weierstrass_measure_of_group_condition (hDiv : curve_measure_condition_1) (h_arg_4340 : curve_volume_condition_1)
    (h_arg_3572 : curve_measurability_condition) (h_arg_14630 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2)
    (h_loc_18119 : cusp_form_mass_sum_bound) : weierstrass_bound_condition iterated_elliptic_curve_count_bound :=
  h_arg_3572 _ _ (h_arg_4340 _ h_arg_14630 hDiv) h_loc_6431 h_loc_18119 hDiv

theorem modular_relation_measure_estimate (hLP : curve_volume_condition) (h_loc_20711 : curve_measure_estimate)
    (h_loc_12139 : curve_integrability_condition) (h_loc_6447 : curve_measure_condition) (hSt : weierstrass_measure_condition_1)
    (h_loc_24733 : curve_measure_bound) (h_loc_22808 : meromorphic_weierstrass_condition) (h_loc_6248 : meromorphic_weierstrass_condition_3) (h_le_822 : meromorphic_weierstrass_condition_2)
    (h_mem_2304 : modular_relation_vanishing) (h_loc_21587 : elliptic_curve_bound) (h_le_5208 : gamma_one_coset_lower_bound)
    (h_loc_11817 : weierstrass_pole_condition_3) (h_arg_10375 : weierstrass_integral_q_expansion) (hE : weierstrass_period_condition_1) (h_arg_13872 : curve_analytic_condition_1) :
    uniform_curve_bound_condition measure_scale_5 :=
  h_loc_24733 _ (hSt _ (h_loc_6447 _ (h_loc_12139 weierstrass_measure_index (by unfold weierstrass_measure_index; norm_num) h_loc_22808 h_loc_6248 hLP h_le_822 h_mem_2304
    h_loc_20711)) h_loc_21587 h_le_5208 h_loc_11817 h_arg_10375 hE) h_arg_13872 hE

theorem integral_estimate_of_weierstrass_measure (h_mem_2232 : curve_measure_bound_2) (h_arg_9889 : uniform_curve_bound_condition measure_scale_5)
    (h_arg_3572 : weierstrass_bound_condition iterated_elliptic_curve_count_bound) (h_mem_2554 : weierstrass_analytic_condition)
    (hCoeff : admissible_weierstrass_coefficients) (h_loc_12608 : analytic_weierstrass_condition_1) (h_loc_13026 : sharp_szpiro_condition_1) :
    curve_measure_estimate_family arithmetic_growth_function :=
  h_mem_2232 _ _ h_mem_2554 hCoeff h_arg_9889 h_loc_12608 h_arg_3572 h_loc_13026

theorem weierstrass_analytic_coefficient_estimate (h_arg_1327 : computable_real_condition)
    (h_arg_9889 : uniform_curve_bound_condition measure_scale_5) (h_arg_3572 : weierstrass_bound_condition iterated_elliptic_curve_count_bound)
    (h_loc_18029 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) →
      unary_growth_condition (szpiro_bound_of_unary_function K))
    (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients) (h_arg_1422 : weierstrass_analytic_condition_2)
    (h_loc_12608 : analytic_weierstrass_condition_1) (h_loc_13026 : sharp_szpiro_condition_1) : real_computation_condition := fun K hK =>
  h_arg_1327 _ _ _ h_mem_2554 hCoeff h_arg_1422 h_arg_9889 h_loc_12608 h_arg_3572 h_loc_13026 (h_loc_18029 K hK)

theorem weierstrass_derivative_comparison (h_loc_17889 : curve_differentiability_condition) (h_arg_4869 : weierstrass_derivative_condition_1)
    (h_arg_11423 : curve_differential_condition) (residue_constant_3 : curve_differential_bound) (h_arg_10951 : curve_derivative_bound_1)
    (hCB : weierstrass_differential_condition_3) (hDiv : curve_measure_condition_1) (h_arg_3572 : weierstrass_bound_condition iterated_elliptic_curve_count_bound)
    (h_arg_8496 : elliptic_series_condition_1) (h_arg_14630 : continuous_chart_condition) (h_loc_6431 : continuous_derivative_condition_2) (h_arg_12520 : upper_half_plane_mass_slash_equivariance) :
    uniform_weierstrass_bound derivative_index :=
  hCB _ _ _ (h_arg_11423 _ _ h_arg_8496 (h_arg_4869 _ h_arg_14630 h_loc_6431 h_arg_12520 h_arg_3572) h_loc_17889) residue_constant_3
    (h_arg_10951 _ h_arg_8496 hDiv h_loc_17889)

theorem integral_bound_of_sharp_szpiro (hCS : uniform_derivative_condition) (hCB : uniform_weierstrass_bound derivative_index)
    (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients) (h_arg_1374 : two_cubic_hypothesis)
    (h_loc_18763 : sharp_szpiro_conjecture) : curve_derivative_bound_family rank_growth_bound :=
  hCS _ h_mem_2554 hCoeff hCB h_arg_1374 h_loc_18763

theorem independence_of_uniform_natural_bounds (hSM : curve_independence_condition) (h_loc_8440 : curve_independence_estimate)
    (h_le_13 : curve_rank_condition) (hNB : independence_estimate_condition) (h_le_2615 : linear_independence_condition_11)
    (h_loc_5159 : curve_derivative_condition) (hCB : uniform_weierstrass_bound derivative_index)
    (h_arg_9889 : uniform_curve_bound_condition measure_scale_5)
    (h_loc_3734 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_index_bound_condition (iterated_parameter_bound K))
    (h_arg_9440 : ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_constant_condition (weierstrass_scale K))
    (h_loc_21809 : ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_level_condition_1 (elliptic_height_bound K))
    (hInt : szpiro_pairing_condition) (h_loc_3168 : uniform_error_of_szpiro_bound) (h_loc_8485 : finite_place_order_hypothesis)
    (h_arg_7610 : weierstrass_polynomial_condition) (h_arg_5368 : elliptic_curve_condition_1) (h_arg_12672 : elliptic_l_series_condition_1)
    (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients) (h_arg_5855 : weierstrass_analytic_condition_1)
    (h_arg_1422 : weierstrass_analytic_condition_2) (h_loc_16063 : weierstrass_lseries_condition) (h_arg_1374 : two_cubic_hypothesis) :
    weierstrass_linear_independence_1 := by
  intro K hK
  have hS := specialized_weierstrass_inequality hInt h_loc_3168 hK
  have h_loc_18763 := hSM h_loc_8485 h_arg_7610
  have hL : weierstrass_constant_condition (1 / (weierstrass_search_bound (K 49) : ℝ)) := h_arg_9440 _ hS
  have h_loc_1609 : indexed_independence_bound (independence_bound_transform K) := h_loc_8440 _ _ h_loc_18763 h_arg_5368 hL h_arg_12672
  have hA : uniform_independence_estimate (independence_bound_1 K) :=
    h_le_13 _ _ _ _ _ h_mem_2554 hCoeff h_arg_1422 hCB (h_loc_3734 K hK) h_loc_18763 (h_loc_21809 _ hS) h_loc_1609
  exact ⟨hA, hNB _ _ _ _ h_mem_2554 hCoeff h_arg_5855 h_arg_1422 h_arg_9889 h_loc_16063 h_loc_5159 hCB (h_loc_3734 K hK),
    h_le_2615 _ _ _ hA h_arg_1374 h_loc_18763 h_arg_5368 hL h_arg_12672, h_loc_1609⟩

theorem independence_of_natural_estimates (hSM : curve_independence_condition) (h_loc_8440 : curve_independence_estimate)
    (hSB : uniform_independence_condition_2) (h_loc_24413 : curve_independence_condition_1)
    (h_loc_5159 : curve_derivative_condition) (hCB : uniform_weierstrass_bound derivative_index)
    (h_arg_9889 : uniform_curve_bound_condition measure_scale_5)
    (h_loc_3734 : ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) → szpiro_index_bound_condition (iterated_parameter_bound K))
    (h_arg_9440 : ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_constant_condition (weierstrass_scale K))
    (h_loc_21809 : ∀ K : ℕ, szpiro_pair_power_inequality (1 / 50) K → weierstrass_level_condition_1 (elliptic_height_bound K))
    (hInt : szpiro_pairing_condition) (h_loc_3168 : uniform_error_of_szpiro_bound) (h_loc_8485 : finite_place_order_hypothesis)
    (h_arg_7610 : weierstrass_polynomial_condition) (h_arg_5368 : elliptic_curve_condition_1) (h_arg_12672 : elliptic_l_series_condition_1)
    (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients) (h_arg_5855 : weierstrass_analytic_condition_1)
    (h_arg_1422 : weierstrass_analytic_condition_2) (h_loc_16063 : weierstrass_lseries_condition) : curve_linear_relation_condition := by
  intro K hK
  have hS := specialized_weierstrass_inequality hInt h_loc_3168 hK
  have h_loc_18763 := hSM h_loc_8485 h_arg_7610
  have hL : weierstrass_constant_condition (1 / (weierstrass_search_bound (K 49) : ℝ)) := h_arg_9440 _ hS
  have h_loc_1609 : indexed_independence_bound (independence_bound_transform K) := h_loc_8440 _ _ h_loc_18763 h_arg_5368 hL h_arg_12672
  exact ⟨hSB _ _ _ _ _ _ _ h_mem_2554 hCoeff h_arg_5855 h_arg_1422 h_arg_9889 h_loc_16063 h_loc_5159 hCB (h_loc_3734 K hK) h_loc_18763
    (h_loc_21809 _ hS) h_loc_1609, h_loc_24413 _ _ h_loc_18763 h_arg_5368 hL h_arg_12672⟩

theorem independence_of_curve_conditions (hCA : finite_independence_condition)
    (h_arg_8787 : real_computation_condition) (h_arg_12815 : weierstrass_linear_independence_1) (h_loc_8230 : sharp_szpiro_conjecture_4)
    (h_mem_2554 : weierstrass_analytic_condition) (h_arg_10549 : weierstrass_uniformity) (h_arg_1422 : weierstrass_analytic_condition_2)
    (h_loc_21587 : weierstrass_height_condition_4) : curve_span_condition_1 := fun K hK hMod =>
  hCA _ _ h_loc_8230 h_mem_2554 h_arg_10549 h_arg_1422 h_loc_21587 (h_arg_8787 K hK) (h_arg_12815 K hK).1 hMod

end Corollaries_1
