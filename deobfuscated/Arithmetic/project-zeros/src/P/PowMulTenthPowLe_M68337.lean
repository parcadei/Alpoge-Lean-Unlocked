module
public import P.PowerGrowthEstimateOfLePow_M84578
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

theorem pow_mul_tenth_pow_le {a b n : ℕ} {T : ℝ} (hab : a + n ≤ b) (hT : T ^ 10 ≤ (2 : ℝ) ^ n) :
    (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ b := by
  calc (2 : ℝ) ^ a * T ^ 10 ≤ 2 ^ a * 2 ^ n := by gcongr
    _ = 2 ^ (a + n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem exists_chain_matrix_scale_exponent : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      ((2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq') ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁) ∧
      ((2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁') ∧
      (Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃) ∧
      (eq' ≤ eq₂ + n) ∧
      ((2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂) ∧
      (Y ^ n * (h * T) ^ c ≤ 2 ^ e₃) := by
  intro C cp ϑ A₁ a c
  refine ⟨c + 10, fun bounded_weighted_family_estimate h_loc_8932 B => ?_⟩
  by_cases theta_pos_1 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_2 theta_pos_1⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * (|B| + (integer_ring_criterion_of_saturation C : ℝ) + 10) := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ := eventually_log_power_bounds K ϑ theta_pos_1
  refine ⟨x₀, fun x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
    T h Y E ρ o ε U δ hW => ?_⟩
  obtain ⟨h_le_2566, h_le_477, -⟩ := hx₀ x hx
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have h_loc_4026 : (0 : ℝ) ≤ integer_ring_criterion_of_saturation C := Nat.cast_nonneg _
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e₃ := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ side := Nat.cast_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have level_ne_one : 1 ≤ Real.log x := le_trans hK1 h_le_477
  have hx1 : 1 ≤ x := h0.one_le_x
  have h_le_5368 : Real.log x ≤ Real.log x ^ 6 := le_self_pow₀ level_ne_one (by norm_num)
  have h_loc_12444 : Real.log x ≤ Real.log x ^ 3 := le_self_pow₀ level_ne_one (by norm_num)
  have hn_ge : K * Real.log x ^ 6 ≤ n := le_trans h_le_2566 h0.measure_eq_of_bound
  have h_le_899 : K * Real.log x ≤ n :=
    le_trans (mul_le_mul_of_nonneg_left h_le_5368 (by linarith)) hn_ge
  have h_le_4001 : 20 * (|B| * Real.log x) ≤ K * Real.log x := by
    rw [hK]; nlinarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have pol_110 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hW.hundred_le_thirtieth_power
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hW.scale_pow_le_2
  have adj_101 : 0 < T := by linarith
  have h_loc_7722 : 1 ≤ h * T := by nlinarith
  have h_le_5646 : 0 < h * T := by linarith
  have h_le_2736 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_loc_7722
  have h_loc_4601 : Real.log T ≤ Real.log (h * T) := Real.log_le_log adj_101 (by nlinarith)
  have h_loc_22029 : (c : ℝ) + 10 ≤ bounded_weighted_family_estimate := by exact_mod_cast h_loc_8932
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hβ : (bounded_weighted_family_estimate : ℝ) * Real.log (h * T) ≤ B * Real.log x := hW.weighted_log_le
  have h_loc_5694 : B * Real.log x ≤ |B| * Real.log x :=
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have h_loc_5194 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlo_156 : (10 : ℝ) * Real.log (h * T) ≤ bounded_weighted_family_estimate * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_2736
  have hcc : (c : ℝ) * Real.log (h * T) ≤ bounded_weighted_family_estimate * Real.log (h * T) :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_2736
  have hn2 : (n : ℝ) / 2 ≤ n * Real.log 2 := by nlinarith
  have h_ne_zero_1243 : T ^ 10 ≤ (2 : ℝ) ^ n := by
    rw [← Real.log_le_log_iff (pow_pos adj_101 _) (pow_pos two_pos _), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hlo_110 : 3 ≤ integer_ring_criterion_of_saturation C := by show 3 ≤ ⌈Real.logb 2 C⌉₊ + 3; omega
  have h_loc_9658 : (integer_ring_criterion_of_saturation C : ℝ) + 6 ≤ Real.log x ^ 3 / 2 := by rw [hK] at h_le_477; linarith
  have h_loc_17422 : ((integer_ring_criterion_of_saturation C : ℝ) + 6) * n ≤ side / 2 := by
    have := mul_le_mul_of_nonneg_right h_loc_9658 form_nonneg_of_mem
    have hs := h0.mul_log_cube_le
    linarith
  have h_loc_6042 : integer_ring_criterion_of_saturation C * n + 6 * n ≤ side := by
    have : ((integer_ring_criterion_of_saturation C * n + 6 * n : ℕ) : ℝ) ≤ side := by push_cast; linarith
    exact_mod_cast this
  have hnp : n ≤ integer_ring_criterion_of_saturation C * n := Nat.le_mul_of_pos_left n (by omega)
  have key : e₁ + n ≤ eq' ∧ eq₂ + n ≤ eq' ∧ e₁' + n ≤ e₁ ∧ e₁' + n ≤ eq₂ ∧ e₃ + n ≤ e₁' ∧
      eq' ≤ eq₂ + n ∧ e₃ + n ≤ eq₂ ∧ e₃ + 6 * n + integer_ring_criterion_of_saturation C * n = side := by
    have h1 := hw.eq_eq
    have h2 := hw.product_le_two_pow
    have h3 := hw.shift_eq_sub
    have h4 := hw.shifted_exponent_eq
    have h5 := hw.final_exponent_eq
    generalize integer_ring_criterion_of_saturation C * n = p at h2 h_loc_6042 hnp ⊢
    omega
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le, differential_generating_system_seven, differential_generating_system_2⟩ := key
  have h_le_5059 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ e₃ := by
    have h_loc_9582 : ((e₃ + 6 * n + integer_ring_criterion_of_saturation C * n : ℕ) : ℝ) = side := by rw [differential_generating_system_2]
    push_cast at h_loc_9582
    have hs := h0.mul_log_cube_le
    linarith
  have h_le_6454 : 1 ≤ Y := hW.height_mul_time_le
  have h_mem_1528 : 0 < Y := by linarith
  have h_le_2571 : 0 ≤ Real.log Y := Real.log_nonneg h_le_6454
  have h_loc_2689 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_scale_le_3 h_loc_5694
  have abv_100 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃ := by
    rw [← Real.log_le_log_iff (mul_pos (pow_pos h_mem_1528 _) (pow_pos h_le_5646 _)) (pow_pos two_pos _),
      Real.log_mul (pow_pos h_mem_1528 _).ne' (pow_pos h_le_5646 _).ne', Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have a1 : 20 * |B| ≤ Real.log x := by rw [hK] at h_le_477; linarith
    have a2 : 20 * |B| * Real.log x ≤ Real.log x * Real.log x :=
      mul_le_mul_of_nonneg_right a1 (by linarith)
    have a3 : Real.log x * Real.log x ≤ Real.log x ^ 3 := by nlinarith
    have h_le_6778 : 0 ≤ |B| * Real.log x := mul_nonneg hB0 (by linarith)
    have h_le_8541 : 16 * |B| * Real.log x ≤ Real.log x ^ 3 := by linarith
    have le_one_sub_inv_mul : 16 * |B| * Real.log x * n ≤ Real.log x ^ 3 * n :=
      mul_le_mul_of_nonneg_right h_le_8541 form_nonneg_of_mem
    have iterate_two_pow_le_ack : (e₃ : ℝ) * (1 / 2) ≤ e₃ * Real.log 2 := mul_le_mul_of_nonneg_left h_loc_5194.le he0
    have iterate_ack_le_higher_ack : 1 * (|B| * Real.log x) ≤ n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_right hn1 h_le_6778
    have a7 : 3 * n * Real.log Y ≤ 3 * n * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left h_loc_2689 (by linarith)
    linarith
  have h_loc_102 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃ := by
    refine le_trans ?_ abv_100
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_6454 (by omega)) (pow_nonneg h_le_5646.le _)
  exact ⟨pow_mul_tenth_pow_le shifted_commutator_sandwich_eq_zero h_ne_zero_1243, pow_mul_tenth_pow_le mul_106 h_ne_zero_1243, pow_mul_tenth_pow_le ad_mul_vec_eq_inclusion_mul_ad_mul_projection h_ne_zero_1243,
    pow_mul_tenth_pow_le scaled_product_le_scaled_sq h_ne_zero_1243, pow_mul_tenth_pow_le connected_invariant_open_comparison h_ne_zero_1243, abv_100, card_orthogonal_set_le,
    pow_mul_tenth_pow_le differential_generating_system_seven h_ne_zero_1243, h_loc_102⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
