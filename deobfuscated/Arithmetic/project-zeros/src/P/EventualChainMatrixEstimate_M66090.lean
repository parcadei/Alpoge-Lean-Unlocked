module
public import P.PowerGrowthEstimateOfLePow_M84578

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

set_option maxHeartbeats 800000 in
theorem eventual_chain_matrix_estimate : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (1 ≤ x) ∧
      (100 ≤ T) ∧
      (1 ≤ h) ∧
      (c * Real.log (h * T) ≤ n / 100) ∧
      (c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20) ∧
      (1 ≤ r) ∧
      (r < m) ∧
      (cp * m ≤ 3 * r) ∧
      (m ≤ n) ∧
      (x ^ (-A₁) ≤ 1 / 10) ∧
      (κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊) ∧
      (k₀ ≤ 0) ∧
      (1 ≤ N₀) ∧
      (ρ ≤ h_arg_10458) ∧
      (ε ≤ 1 / 4) ∧
      (o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U) ∧
      (U ≤ T ^ (1 / 1000 : ℝ) / 2) ∧
      (C * ε + log_growth_scale T ≤ 1) ∧
      ((120 : ℝ) ≤ T ^ (1 / 100 : ℝ)) ∧
      (C ^ 2 * (r + 1) ≤ ChainMatrixConditions * r) ∧
      (C * Real.sqrt (r + 1) * Real.log T ≤ x) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, ?_⟩
  intro bounded_weighted_family_estimate h_loc_8932 B
  have e1 : ∀ᶠ T : ℝ in Filter.atTop, (120 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 120
  have e2 : ∀ᶠ T : ℝ in Filter.atTop, log_growth_scale T < 1 / 2 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 3) ^ 9)).eventually
      (gt_mem_nhds (by norm_num))
  have spe_100 : ∀ᶠ T : ℝ in Filter.atTop, (c : ℝ) * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).const_mul_left
      (c : ℝ)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with T hT h1
    simp only [Real.norm_eq_abs] at hT
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hT
    linarith [le_abs_self ((c : ℝ) * Real.log T)]
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (100 : ℝ)).and (e1.and (e2.and spe_100)))
  by_cases hpos : 0 < ϑ ∧ 0 < cp
  swap
  · refine ⟨0, ?_⟩
    intro x _ η n m L side h0
    exact absurd ⟨h0.theta_pos_2, h0.coefficient_pos⟩ hpos
  obtain ⟨theta_pos_1, hcp⟩ := hpos
  have definable_exists_bounded_degree : ∀ᶠ x : ℝ in Filter.atTop, (c : ℝ) * (|B| * Real.log x) ≤ x ^ ϑ / 100 := by
    have hb := ((isLittleO_log_rpow_atTop theta_pos_1).const_mul_left ((c : ℝ) * |B|)).bound
      (by norm_num : (0 : ℝ) < 1 / 100)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith [le_abs_self ((c : ℝ) * |B| * Real.log x)]
  have analytic_matrix_criterion : ∀ᶠ x : ℝ in Filter.atTop, C * (|B| * Real.log x) ≤ Real.sqrt x := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
      (C * |B|)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [Real.sqrt_eq_rpow]
    linarith [le_abs_self (C * |B| * Real.log x)]
  have exists_double_option_extension : ∀ᶠ x : ℝ in Filter.atTop, (6 : ℝ) ≤ cp * (cp * x ^ ϑ) :=
    (((tendsto_rpow_atTop theta_pos_1).const_mul_atTop hcp).const_mul_atTop hcp).eventually_ge_atTop 6
  have mul_exp_eq_of_sum_eq : ∀ᶠ x : ℝ in Filter.atTop, 2 * C + 2 ≤ x ^ ϑ :=
    (tendsto_rpow_atTop theta_pos_1).eventually_ge_atTop (2 * C + 2)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (definable_exists_bounded_degree.and (analytic_matrix_criterion.and (exists_double_option_extension.and (mul_exp_eq_of_sum_eq.and (Filter.eventually_ge_atTop (max T₀ 10))))))
  refine ⟨x₁, ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hW
    T h Y E ρ o ε U δ hH
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed⟩ := hx₁ x hx
  have hx1 : 1 ≤ x := h0.one_le_x
  have hx0 : 0 < x := by linarith
  have h_ne_zero_906 : 10 ≤ x := (le_max_right _ _).trans bracket_eq_zero_of_fixed
  have hC : 1 ≤ C := h0.one_le_constant
  have h_loc_7052 : 1 ≤ bounded_weighted_family_estimate := h_loc_8932
  have h_loc_6446 : x ≤ T := by
    have : x ≤ x ^ bounded_weighted_family_estimate := by
      first
        | exact le_self_pow₀ hx1 (by omega)
        | exact le_self_pow hx1 (by omega)
    exact this.trans hH.hundred_le_thirtieth_power
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := hT₀ T (((le_max_left _ _).trans bracket_eq_zero_of_fixed).trans h_loc_6446)
  have pol_110 : 1 ≤ T := by linarith
  have h_le_3732 : 1 ≤ h := (one_le_pow₀ pol_110).trans hH.scale_pow_le_2
  have h_loc_23286 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_loc_16353 : 1 ≤ h * T := by nlinarith
  have h_le_4130 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_loc_16353
  have h_le_2736 : Real.log (h * T) ≤ |B| * Real.log x := by
    have h1 := hH.weighted_log_le
    have h_loc_1331 : (1 : ℝ) ≤ bounded_weighted_family_estimate := by exact_mod_cast h_loc_7052
    nlinarith [mul_nonneg (sub_nonneg.2 h_loc_1331) h_le_4130,
      mul_le_mul_of_nonneg_right (le_abs_self B) h_loc_23286]
  have h_loc_4601 : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have h_ne_zero_849 : 0 ≤ Real.log T := Real.log_nonneg pol_110
  have hn : x ^ ϑ ≤ n := h0.measure_eq_of_bound
  have hn2 : 2 * C + 2 ≤ (n : ℝ) := lie_bracket_matrix_intertwine.trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.nat_abs_le_level_bound
  have h_le_4555 : cp ≤ 1 :=
    le_of_mul_le_mul_right (by linarith [h0.m_ge] : cp * n ≤ 1 * n) hnpos
  have h_le_1397 : 6 ≤ cp * m := by
    have h1 : cp * x ^ ϑ ≤ m :=
      (mul_le_mul_of_nonneg_left hn hcp.le).trans h0.m_ge
    exact map_ring_bifiltration_exp_mul_exp.trans (mul_le_mul_of_nonneg_left h1 hcp.le)
  have h_loc_20933 : (6 : ℝ) ≤ m := by nlinarith
  have hlo_128 : 3 ≤ r := by
    rw [hW.r_eq]
    apply Nat.le_floor
    push_cast
    linarith
  have h_lt_28 : (3 : ℝ) ≤ r := by exact_mod_cast hlo_128
  have h_le_7653 : (r : ℝ) ≤ cp * m / 2 := by
    rw [hW.r_eq]
    exact Nat.floor_le (by linarith)
  have h_lt_771 : cp * m / 2 < (r : ℝ) + 1 := by
    rw [hW.r_eq]
    exact Nat.lt_floor_add_one _
  have h_loc_15035 : (r : ℝ) < m := by nlinarith
  have hrm : r < m := by exact_mod_cast h_loc_15035
  have h_loc_7350 : (r : ℝ) + 1 ≤ x := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
    have h2 : x ^ (0.95 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    push_cast at h1
    linarith [h0.scale_error_le_fourth_pow]
  have hxA : x ^ (-A₁) ≤ 1 / 10 := by
    rw [Real.rpow_neg hx0.le]
    have h1 : (10 : ℝ) ≤ x ^ A₁ := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [h0.twenty_le_scale] : (1 : ℝ) ≤ A₁)
      rw [Real.rpow_one] at this
      linarith
    rw [one_div]
    first
      | exact inv_anti₀ (by norm_num) h1
      | exact h_arg_9732 (by norm_num) h1
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h0.log_bound_6
  have hnn : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hnpos.le, Real.rpow_two]
  have hε2 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h1 := hH.epsilon_le_one_div_hundred
    rw [hnn] at h1
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h2C : 2 * C ≤ (n : ℝ) ^ 2 := by nlinarith
  have h_lt_236 : C * ε ≤ 1 / 2 := by
    have h1 : C * (2 * (C * ε)) ≤ C * 1 :=
      calc C * (2 * (C * ε)) = (C * ε) * (2 * C) := by ring
        _ ≤ (C * ε) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2C (mul_nonneg (by linarith) hH.epsilon_nonneg)
        _ = C * (ε * (n : ℝ) ^ 2) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hε2 (by linarith)
    have := le_of_mul_le_mul_left h1 (by linarith)
    linarith
  refine ⟨hx1, t1, h_le_3732, ?_, integral_base_of_positive_level, by omega, hrm, by linarith, h0.nat_abs_le_level_bound, hxA, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hH.root_submonoid_le, by linarith, t2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h_le_2736 (Nat.cast_nonneg c)
    linarith
  · rw [hW.kappa_eq_ceil_inv_sq]
    rfl
  · rw [hW.k₀_eq]
    have hq : Real.log (x ^ (-A₁)) / η ≤ 0 := by
      have hl : Real.log (x ^ (-A₁)) ≤ 0 :=
        Real.log_nonpos (Real.rpow_nonneg hx0.le _) (by linarith)
      rw [div_le_iff₀ hη]
      linarith
    have : ⌊Real.log (x ^ (-A₁)) / η⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · rw [hW.modulus_eq_prod]
    have hp : (0 : ℝ) < logarithmic_weight_2 a x ^ 25 := pow_pos (Real.rpow_pos_of_pos hx0 _) 25
    have := Nat.ceil_pos.mpr hp
    unfold degree_sum_le_cubic_bound
    omega
  · rw [hW.log_value_eq]
    unfold logarithmic_weight_2 determinant_equations_of_local_bounds
    exact hH.total_degree_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left a 4]))
  · have h4 : (4 : ℝ) ≤ n := by linarith
    have h_lt_382 : (16 : ℝ) ≤ (n : ℝ) ^ 2 :=
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
    linarith [mul_le_mul_of_nonneg_left h_lt_382 hH.epsilon_nonneg]
  · exact hH.valuation_le_one_of_integral_model.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  · linarith [hH.hundred_le_u_of_scale_separation, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (1 / 1000 : ℝ)]
  · have hCf : 100 * C ^ 4 ≤ ChainMatrixConditions := by
      rw [hW.chain_conditions_eq]
      unfold eval_two_relation_of_algebraic_coefficients
      have h1 : 0 ≤ 1 / cp := by positivity
      have h2 : (0 : ℝ) ≤ (integer_ring_criterion_of_saturation C : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 100 * C ^ 4) h1]
    have submodule_geometry_eq : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    have hr0 : (0 : ℝ) ≤ r := by linarith
    linarith [mul_le_mul_of_nonneg_right hCf hr0, mul_le_mul_of_nonneg_right submodule_geometry_eq hr0,
      mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r) (sq_nonneg C),
      mul_nonneg (sq_nonneg C) hr0, mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ C) 4) hr0]
  · have hs : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt h_loc_7350
    have h_le_1259 : C * Real.log T ≤ Real.sqrt x :=
      (mul_le_mul_of_nonneg_left (h_loc_4601.trans h_le_2736) (by linarith)).trans f2
    calc C * Real.sqrt ((r : ℝ) + 1) * Real.log T
        = Real.sqrt ((r : ℝ) + 1) * (C * Real.log T) := by ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul hs h_le_1259 (mul_nonneg (by linarith) h_ne_zero_849) (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx0.le

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
