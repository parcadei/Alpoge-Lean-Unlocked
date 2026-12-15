module
public import P.PowerGrowthEstimateOfLePow_M84578
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

theorem eventual_log_scale_chain_bound : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T) ∧
      (U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T) ∧
      (C * (log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1) ≤ ChainMatrixConditions * (E + n ^ 2)) := by
  intro C cp ϑ A₁ a c
  refine ⟨3000, fun bounded_weighted_family_estimate h_loc_8932 B => ?_⟩
  by_cases theta_pos_1 : 0 < ϑ
  swap
  · refine ⟨0, fun x _ η n m L side H0 => ?_⟩
    exact absurd H0.theta_pos_2 theta_pos_1
  obtain ⟨modular_invariant_identity, hxF⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  obtain ⟨shifted_weierstrass_value, hxL⟩ := eventually_log_power_bounds 4 ϑ theta_pos_1
  refine ⟨|modular_invariant_identity| + |shifted_weierstrass_value| + 320000 * c + 160, ?_⟩
  intro x hx η n m L side H0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 W T h Y E ρ o ε U δ complex_parameter_locus
  have h_le_1419 : modular_invariant_identity ≤ x := by linarith [le_abs_self modular_invariant_identity, abs_nonneg shifted_weierstrass_value, abs_nonneg modular_invariant_identity]
  have h_le_8222 : shifted_weierstrass_value ≤ x := by linarith [le_abs_self shifted_weierstrass_value, abs_nonneg shifted_weierstrass_value, abs_nonneg modular_invariant_identity]
  have hxc : 320000 * (c : ℝ) + 160 ≤ x := by linarith [abs_nonneg shifted_weierstrass_value, abs_nonneg modular_invariant_identity]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_le_8100, hn1, h_le_4404, -, h_loc_16964, h_loc_16694, -⟩ :=
    hxF x h_le_1419 η n m L side H0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 W
  obtain ⟨h_loc_3459, -, -⟩ := hxL x h_le_8222
  have hx1 : 1 ≤ x := H0.one_le_x
  have hx0 : 0 < x := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have integral_finset : 1 ≤ C := H0.one_le_constant
  have hcp : 0 < cp := H0.coefficient_pos
  have pol_110 : 1 ≤ T := (one_le_pow₀ hx1).trans complex_parameter_locus.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have h_loc_8932 : (3000 : ℝ) ≤ bounded_weighted_family_estimate := by exact_mod_cast h_loc_8932
  have hu : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h := rpow_le_of_exponent_bound (k := 1) (s := 1 / 2000) complex_parameter_locus.hundred_le_thirtieth_power hx1 (by norm_num) (by linarith)
    simpa using h
  set u := T ^ (1 / 2000 : ℝ) with h_arg_6372
  have hu0 : 0 < u := by linarith
  have htu : T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [h_arg_6372, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_loc_3903 : Real.log T ≤ 2000 * u := by
    have h1 : Real.log u = (1 / 2000) * Real.log T := by rw [h_arg_6372, Real.log_rpow adj_101]
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
    linarith
  have h_le_5037 : 0 ≤ Real.log T := Real.log_nonneg pol_110
  have exc_100 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_le_6659 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ eq' := Nat.cast_nonneg _
  have hnx : (n : ℝ) ≤ x := by linarith
  have hrn : (r : ℝ) ≤ n := by
    have : r ≤ n := by omega
    exact_mod_cast this
  have heq : (eq' : ℝ) ≤ side := by
    have : eq' ≤ side := by rw [W.eq_eq]; omega
    exact_mod_cast this
  have exists_mvpolynomial_of_bivariate : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r ≤ 4 * x ^ 2 := by
    have h1 : side * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left exc_100 hs0
      linarith
    have h2 : eq' * Real.log 2 ≤ x := by
      have := mul_le_mul_of_nonneg_left exc_100 he0
      linarith
    have h3 : C * n ≤ x * x := mul_le_mul h_loc_16694 hnx form_nonneg_of_mem hx0.le
    have h4 : C * r ≤ x * x := mul_le_mul h_loc_16694 (hrn.trans hnx) hr0 hx0.le
    have hxx : x ≤ x * x := by
      have := mul_le_mul_of_nonneg_left hx1 hx0.le
      linarith
    have hsq : x ^ 2 = x * x := by ring
    linarith
  have hx3 : x ^ 3 ≤ u ^ 2 := by
    rw [← htu]
    have h := rpow_le_of_exponent_bound (k := 3) (s := 1 / 1000) complex_parameter_locus.hundred_le_thirtieth_power hx1 (by norm_num) (by linarith)
    have h' : x ^ (3 : ℝ) = x ^ 3 := by norm_num
    rwa [h'] at h
  have h_loc_7681 : 4 * x ^ 2 ≤ u ^ 2 / 40 := by
    have h := mul_le_mul_of_nonneg_right (show (160 : ℝ) ≤ x by linarith) (sq_nonneg x)
    have h' : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have h_loc_332 : 4 * c * Real.log T ≤ u ^ 2 / 40 := by
    have h1 : 4 * c * Real.log T ≤ 4 * c * (2000 * u) := by
      apply mul_le_mul_of_nonneg_left h_loc_3903; positivity
    have h2 : 320000 * (c : ℝ) ≤ u := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hu0.le
    have h4 : u * u = u ^ 2 := by ring
    linarith
  have hS : side * Real.log 2 + C * n + eq' * Real.log 2 + C * r + 4 * c * Real.log T ≤
      T ^ (1 / 1000 : ℝ) / 20 := by rw [htu]; linarith
  have hU := complex_parameter_locus.hundred_le_u_of_scale_separation
  have h_le_1542 : 0 ≤ C * n := by positivity
  have h_loc_1261 : 0 ≤ C * r := by positivity
  have exists_bounded_automorphy_factor_1 : 0 ≤ side * Real.log 2 := by positivity
  have h_le_2620 : 0 ≤ eq' * Real.log 2 := by positivity
  have nonvanishing_on_closed_ball_of_frequently : 0 ≤ c * Real.log T := by positivity
  have exc_101 : 0 ≤ T ^ (1 / 1000 : ℝ) := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h_loc_6540 : (1 : ℝ) ≤ n := by
    have h := H0.measure_eq_of_bound
    have : (1 : ℝ) ≤ x ^ ϑ := Real.one_le_rpow hx1 theta_pos_1.le
    linarith
  have hε := complex_parameter_locus.epsilon_le_one_div_hundred
  have h_loc_7038 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    rw [Real.rpow_neg form_nonneg_of_mem, Real.rpow_two] at hε
    have h := mul_le_mul_of_nonneg_right hε (sq_nonneg (n : ℝ))
    rwa [inv_mul_cancel₀ (by positivity)] at h
  have h_le_2154 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hz : side * Real.log 2 ≤ 2 * n * Real.log x ^ 3 := by
    have := mul_le_mul_of_nonneg_left exc_100 hs0
    linarith [H0.dist_le_four_of_shared_coordinate]
  have h_loc_8439 : 0 ≤ side * Real.log 2 := exists_bounded_automorphy_factor_1
  have hε0 := complex_parameter_locus.epsilon_nonneg
  have h_loc_25213 : 4 * Real.log x ^ 6 ≤ n := by linarith [H0.measure_eq_of_bound]
  have h_loc_5504 : ε * n * (side * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have h1 : (side * Real.log 2) ^ 2 ≤ (2 * n * Real.log x ^ 3) ^ 2 := pow_le_pow_left₀ h_loc_8439 hz 2
    have h2 : ε * n * (side * Real.log 2) ^ 2 ≤ ε * n * (2 * n * Real.log x ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : ε * n * (2 * n * Real.log x ^ 3) ^ 2 = (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) := by ring
    have h4 : (ε * (n : ℝ) ^ 2) * (n * (4 * Real.log x ^ 6)) ≤ 1 * (n * n) := by
      apply mul_le_mul h_loc_7038 (mul_le_mul_of_nonneg_left h_loc_25213 form_nonneg_of_mem) (by positivity) (by norm_num)
    rw [h3] at h2
    have h5 : (1 : ℝ) * (n * n) = (n : ℝ) ^ 2 := by ring
    linarith
  set DifferentialHeightData : ℝ := E + n ^ 2 with h_loc_11380
  have h_loc_1940 := complex_parameter_locus.error_nonneg
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ h_loc_6540
  have polynomial_condition_6 : 1 ≤ DifferentialHeightData := by linarith
  have tan_101 : 0 ≤ ((m : ℝ) + 1) / (r + 1) := by positivity
  have combine_arithmetic_bounds : E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 ≤ 3 * DifferentialHeightData := by linarith
  have h_loc_2407 : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  set P : ℝ := 12 * C / cp with hP
  have hP0 : 0 ≤ P := by positivity
  have hX1 : X₁ C n m r side E ε ≤ P * DifferentialHeightData := by
    unfold X₁
    have h1 : ((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
        4 / cp * (3 * DifferentialHeightData) := mul_le_mul h_loc_16964 combine_arithmetic_bounds h_loc_2407 (by positivity)
    have h2 : C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) ≤
        C * (4 / cp * (3 * DifferentialHeightData)) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : C * (4 / cp * (3 * DifferentialHeightData)) = P * DifferentialHeightData := by rw [hP]; field_simp; ring
    calc C * (((m : ℝ) + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)
        = C * (((m : ℝ) + 1) / (r + 1) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by ring
      _ ≤ P * DifferentialHeightData := h2.trans h3.le
  have h_loc_23746 : (n : ℝ) ^ 2 ≤ DifferentialHeightData := by linarith
  have h_loc_22134 : ∀ X K : ℝ, X ≤ K * DifferentialHeightData → log_growth_profile C n X ≤ C * (K + 1) * DifferentialHeightData := by
    intro X K hX
    unfold log_growth_profile
    have : X + n ^ 2 ≤ (K + 1) * DifferentialHeightData := by linarith
    calc C * (X + n ^ 2) ≤ C * ((K + 1) * DifferentialHeightData) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (K + 1) * DifferentialHeightData := by ring
  have hA1 := h_loc_22134 _ _ hX1
  have hA2 := h_loc_22134 _ _ hA1
  have hfin : C * (log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * DifferentialHeightData := by
    have : log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1 ≤ (C * (C * (P + 1) + 1) + 1) * DifferentialHeightData := by linarith
    calc C * (log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1) ≤ C * ((C * (C * (P + 1) + 1) + 1) * DifferentialHeightData) :=
          mul_le_mul_of_nonneg_left this (by linarith)
      _ = C * (C * (C * (P + 1) + 1) + 1) * DifferentialHeightData := by ring
  have h_loc_16179 : C * (C * (C * (P + 1) + 1) + 1) ≤ ChainMatrixConditions := by
    rw [W.chain_conditions_eq]
    unfold eval_two_relation_of_algebraic_coefficients
    have hlo_110 : (0 : ℝ) ≤ integer_ring_criterion_of_saturation C := Nat.cast_nonneg _
    have matrix_geometry_identity : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ integral_finset (by norm_num)
    have finite_group_eq : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ integral_finset (by norm_num)
    have submodule_geometry_eq : C ≤ C ^ 4 := by
      have := pow_le_pow_right₀ integral_finset (show 1 ≤ 4 by norm_num)
      simpa using this
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : C * (C * (C * (P + 1) + 1) + 1) = 12 * C ^ 4 * (1 / cp) + C ^ 3 + C ^ 2 + C := by
      rw [hP]; field_simp
    have h_le_7650 : 0 ≤ 1 / cp := by positivity
    have h_ne_zero_1047 : 0 ≤ C ^ 4 := by positivity
    have h_le_6550 : 0 ≤ C ^ 4 * (1 / cp) := by positivity
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    linarith
  calc C * (log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1) ≤ C * (C * (C * (P + 1) + 1) + 1) * DifferentialHeightData := hfin
    _ ≤ ChainMatrixConditions * DifferentialHeightData := mul_le_mul_of_nonneg_right h_loc_16179 (by linarith)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
