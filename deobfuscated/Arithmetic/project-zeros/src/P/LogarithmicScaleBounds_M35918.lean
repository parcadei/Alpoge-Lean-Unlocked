module
public import Mathlib
public import P.EventuallyOneLeScaleProduct_M94302
public import P.EventualChainMatrixEstimate_M66090
public import P.SmallParameterPowerBound_M61540
public import P.ExpLePowMulExp_M99969
public import P.ErrorLeInvTwoPow_M51752
public import P.PowMulTenthPowLe_M68337
public import P.ChainEstimateOfLargeExponent_M86854
public import P.ExistsQuarticDuplicationMatrix_M54448
public import P.EventualLogScaleChainBound_M35601
public import P.SmallPowerErrorBound_M00839
public import P.RpowNegLeOfScale_M23421

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

def log_growth_scale (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure LogarithmicScaleBounds_1 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  log_growth_bound_1 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  coeff_gap_sub_one : 0 < η
  error_le_inv_two_pow : η ≤ 1 / 10000
  measure_eq_of_bound : 2 ≤ n

def log_scale_bound (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def logarithmic_error_bound (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * log_scale_bound N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def log_growth_bound_2 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (logarithmic_error_bound C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def log_104 (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o ε : ℝ) : ℝ :=
  C * (C * ε + log_growth_scale T) + C * r ^ 2 * log_scale_bound N₀ κ T o + h_arg_14000 ^ (-A)

def logarithmic_error_bound_1 (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o ε : ℝ) : ℝ := C * (log_104 C A r N₀ κ h_arg_14000 T o ε + log_growth_scale T)

def weighted_characteristic_integral (C A : ℝ) (r N₀ κ : ℕ) (h_arg_14000 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + log_growth_scale T) + C * r ^ 2 * log_scale_bound N₀ κ T o + h_arg_14000 ^ (-A) + log_growth_scale T)

def log_scale_error (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * log_scale_bound N₀ κ T o + log_growth_scale T + C / T + log_growth_scale T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def log_growth_profile (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)

structure LogarithmicScaleBounds (C ChainMatrixConditions A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 T h Y E ρ o ε U δ : ℝ) : Prop where
  one_le_x : 1 ≤ x
  hundred_le_thirtieth_power : 100 ≤ T
  scale_pow_le_2 : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  mul_log_le_rpow_div : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  half_le_radius : 1 ≤ r
  succ_rank_le_scale : r < m
  valuation_condition_mul_right : cp * m ≤ 3 * r
  nat_abs_le_level_bound : m ≤ n
  rpow_neg_le_tenth : x ^ (-A₁) ≤ 1 / 10
  kappa_eq_ceil_inv_sq : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  initial_index_nonpos : k₀ ≤ 0
  initial_index_pos : 1 ≤ N₀
  log_scale_bounds_2 : LogarithmicScaleBounds_1 c h_arg_10458 T h Y η n (L * (m + 1))
  eight_le_level : h_arg_10458 ^ 25 ≤ (N₀ * κ : ℕ)
  period_index_le_exp : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  side_log_le_bound : side * Real.log 2 ≤ h_arg_10458
  volume_le_two_pow_side : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  eta_le_side_log_inv_cube : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  transform_relation_coeffs : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  total_degree_le : ρ ≤ h_arg_10458
  epsilon_le_one_div_hundred : ε ≤ 1 / 4
  valuation_le_one_of_integral_model : o ≤ T ^ (-(6 / 10 : ℝ))
  hundred_le_u_of_scale_separation : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  root_submonoid_le : U ≤ T ^ (1 / 1000 : ℝ) / 2
  logarithmic_scale_bounds : LogarithmicScaleBounds_1 c h_arg_14000 T h Y η n (L * (r + 1) * N₀ * κ)
  constant_le_scale : C ≤ h_arg_14000
  inv_rpow_le_scale : (x ^ (-A₁))⁻¹ ≤ h_arg_14000
  side_eq : side ≤ eq' + 4 * n
  weighted_dyadic_le_two_pow_side : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  side_log_le_scale : side * Real.log 2 ≤ h_arg_14000
  volume_le_two_pow_eq_prime : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  product_le_two_pow : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  ratio_pow_le_two_pow_first : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  size_le_two_pow_first : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : h_arg_10458 ^ C * (N₀ * κ : ℕ) ≤ h_arg_14000
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  error_le_neg_three_fifths : log_scale_bound N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  mul_epsilon_add_error_le_one : C * ε + log_growth_scale T ≤ 1
  rpow_le_side_remainder : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  logarithmic_scale_bounds_2 : LogarithmicScaleBounds_1 c h_arg_2544 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  exp_neg_le_primary_scale : Real.exp (-(k₀ * η)) ≤ h_arg_2544
  pow_le_index_1 : h_arg_2544 ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  first_pow_mul_le_eq_prime : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  secondary_pow_mul_le_eq_prime : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  refined_pow_mul_le_first : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  refined_pow_mul_le_secondary : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  third_pow_mul_le_refined : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  volume_le_two_pow_third : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  eq_prime_le_secondary_add_dim : eq' ≤ eq₂ + n
  eq_prime_log_le_primary_scale : eq' * Real.log 2 ≤ h_arg_2544
  eta_le_eq_log_inv_cube : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : h_arg_14000 ^ C ≤ h_arg_2544
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * log_growth_profile C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  error_le_half_decay : logarithmic_error_bound C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  weighted_degree_le_total_degree_mul : log_104 C A r N₀ κ h_arg_14000 T o ε ≤ 1 / 4
  weighted_error_le_dim_sq : log_104 C A r N₀ κ h_arg_14000 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  rpow_le_dim_remainder : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  large_rpow : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  rescaled_log_bounds : LogarithmicScaleBounds_1 c h_arg_11184 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  exp_neg_le_secondary_scale : Real.exp (-(k₀ * η)) ≤ h_arg_11184
  third_pow_mul_le_secondary : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  size_le_two_pow_third : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  secondary_log_le_scale : eq₂ * Real.log 2 ≤ h_arg_11184
  R₃ : h_arg_2544 ^ C * N' ≤ h_arg_11184
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) ≤ h * T
  combined_scale_sq_le_count : (10 * (h_arg_2544 ^ C * N') + h_arg_11184 ^ C) ^ 2 ≤ N''
  count_le_time : (N'' : ℝ) ≤ T
  weighted_count_bound : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  count_error_le_decay : log_growth_bound_2 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  log_error_le_one : logarithmic_error_bound_1 C A r N₀ κ h_arg_14000 T o ε ≤ 1
  log_margin_le : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  scaled_count_le_rpow : C * N' * (100 + h_arg_2544 ^ C) ≤ T ^ (1 / 100 : ℝ)
  iterated_bound_le_energy : C * (log_growth_profile C n (log_growth_profile C n (X₁ C n m r side E ε)) + 1) ≤ ChainMatrixConditions * (E + n ^ 2)
  sqrt_mul_log_le : C * Real.sqrt (r + 1) * Real.log T ≤ x
  scaled_error_le_neg_pow : 10 * Real.sqrt N'' * (log_growth_bound_2 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  sq_mul_succ_le_linear : C ^ 2 * (r + 1) ≤ ChainMatrixConditions * r
  half_le_remainder : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  delta_error_bound : 10 * weighted_characteristic_integral C A r N₀ κ h_arg_14000 T o δ + log_growth_scale T ≤ ChainMatrixConditions * δ + x ^ (-(A₁ / 3))
  total_error_le_rpow : C * log_scale_error C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + log_growth_scale T ≤ x ^ (-(A₁ / 3))
  weighted_count_le_rpow : N'' * (10 * (C * N' * (100 + h_arg_2544 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  count_error_le_inv_sqrt : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  epsilon_error_bound : 10 * logarithmic_error_bound_1 C A r N₀ κ h_arg_14000 T o ε + log_growth_scale T ≤ ChainMatrixConditions * ε + x ^ (-(A₁ / 3))

theorem LogarithmicScaleBounds_1.logarithmic_scale_bounds_1 {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : LogarithmicEstimates_1.LogarithmicScaleBounds_1 c Θ T h Y η n M) :
    LogarithmicScaleBounds_1 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.log_growth_bound_1, hS.hT, hS.coeff_gap_sub_one, hS.error_le_inv_two_pow, hS.measure_eq_of_bound⟩

theorem exists_eventual_power_window : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ ChainMatrixConditions : ℝ, 1 ≤ ChainMatrixConditions ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ ChainMatrixConditions * n ∧ (eq₂ : ℝ) - e₃ ≤ ChainMatrixConditions * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      LogarithmicScaleBounds C ChainMatrixConditions (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have hlo_110 : (0 : ℝ) ≤ LogarithmicEstimates_1.integer_ring_criterion_of_saturation C := Nat.cast_nonneg _
  have h_loc_6369 : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients C cp, by unfold LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients; linarith, ?_⟩
  intro ϑ A₁ theta_pos_1 hA₁ c₀ a
  obtain ⟨h_arg_11992, h_arg_12437⟩ := LogarithmicEstimates_1.eventual_chain_matrix_estimate C cp ϑ A₁ a c₀
  obtain ⟨h_arg_3851, h_arg_2789⟩ := LogarithmicEstimates_1.exists_log_scale_chain_threshold C cp ϑ A₁ a c₀
  obtain ⟨h_arg_7728, h_arg_13339⟩ := LogarithmicEstimates_1.uniform_chain_bound_of_log_scale C cp ϑ A₁ a c₀
  obtain ⟨h_arg_4573, h_arg_1761⟩ := LogarithmicEstimates_1.eventual_logarithmic_chain_control C cp ϑ A₁ a c₀
  obtain ⟨h_arg_2182, h_arg_8600⟩ := LogarithmicEstimates_1.exists_chain_matrix_scale_exponent C cp ϑ A₁ a c₀
  obtain ⟨h_arg_5781, h_arg_202⟩ := LogarithmicEstimates_1.chain_estimate_of_large_exponent C cp ϑ A₁ a c₀
  obtain ⟨h_arg_6194, h_arg_1002⟩ := LogarithmicEstimates_1.eventual_uniform_chain_scale_bound C cp ϑ A₁ a c₀
  obtain ⟨h_arg_11457, h_loc_2635⟩ := LogarithmicEstimates_1.eventual_log_scale_chain_bound C cp ϑ A₁ a c₀
  obtain ⟨h_arg_14395, h_arg_1764⟩ := LogarithmicEstimates_1.exists_chain_matrix_threshold C cp ϑ A₁ a c₀
  obtain ⟨h_arg_9893, h_arg_10935⟩ := LogarithmicEstimates_1.exists_chain_matrix_threshold_1 C cp ϑ A₁ a c₀
  obtain ⟨h_arg_12085, h_arg_1127⟩ := LogarithmicEstimates_1.eventually_one_le_scale_product C cp ϑ A₁ a
  refine ⟨LogarithmicEstimates_1.relation_witness_weight C A₁ a, c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893, by omega, ?_⟩
  intro B
  obtain ⟨h_arg_10521, h_arg_13158⟩ := h_arg_12437 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_1950, h_arg_468⟩ := h_arg_2789 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_6427, h_arg_1975⟩ := h_arg_13339 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_8773, h_arg_1524⟩ := h_arg_1761 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_9014, h_arg_14438⟩ := h_arg_8600 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_3633, h_arg_2309⟩ := h_arg_202 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_6390, h_arg_5227⟩ := h_arg_1002 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_8228, h_arg_6842⟩ := h_loc_2635 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_3749, h_arg_12378⟩ := h_arg_1764 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  obtain ⟨h_arg_2834, h_arg_6938⟩ := h_arg_10935 (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) (by omega) B
  refine ⟨1 + |h_arg_12085| + |h_arg_10521| + |h_arg_1950| + |h_arg_6427| + |h_arg_8773| + |h_arg_9014| + |h_arg_3633| + |h_arg_6390| + |h_arg_8228| + |h_arg_3749| + |h_arg_2834|, ?_, ?_⟩
  · linarith [abs_nonneg h_arg_12085, abs_nonneg h_arg_10521, abs_nonneg h_arg_1950, abs_nonneg h_arg_6427, abs_nonneg h_arg_8773, abs_nonneg h_arg_9014, abs_nonneg h_arg_3633, abs_nonneg h_arg_6390, abs_nonneg h_arg_8228, abs_nonneg h_arg_3749, abs_nonneg h_arg_2834]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |h_arg_12085| + |h_arg_10521| + |h_arg_1950| + |h_arg_6427| + |h_arg_8773| + |h_arg_9014| + |h_arg_3633| + |h_arg_6390| + |h_arg_8228| + |h_arg_3749| + |h_arg_2834| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834]
  have H0 : LogarithmicEstimates_1.LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, theta_pos_1, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := h_arg_1127 x (by linarith [le_abs_self h_arg_12085, habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834]) η n m L side H0
  refine ⟨LogarithmicEstimates_1.degree_sum_le_cubic_bound a x, LogarithmicEstimates_1.exists_integral_lift_of_integer A₁ x, LogarithmicEstimates_1.pow_le_pow_of_exponent_bound C A₁ a x, LogarithmicEstimates_1.power_growth_estimate_of_le_pow C A₁ a x, side - 4 * n,
    side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n, side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n, side - 4 * n - n,
    side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n - n, LogarithmicEstimates_1.logarithmic_weight_2 a x, LogarithmicEstimates_1.paired_theta_value C A₁ a x, LogarithmicEstimates_1.exists_scaled_theta_polynomials C A₁ a x,
    LogarithmicEstimates_1.logarithmic_error_1 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients C cp := by unfold LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n - n + (LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n + n) := by
      generalize LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n - n : ℕ) : ℝ) +
        (LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n + n) := by exact_mod_cast hle
    have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (LogarithmicEstimates_1.integer_ring_criterion_of_saturation C : ℝ) + 1 ≤ LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients C cp := by unfold LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh h_loc_16353 hY h_loc_480 h_loc_16118 hE hρ h_loc_21922 ho hε₀ hε hδ hU₁ hU₂
  have W : LogarithmicEstimates_1.ChainParameterIdentities C cp A₁ a x η n m side (LogarithmicEstimates_1.eval_two_relation_of_algebraic_coefficients C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (LogarithmicEstimates_1.degree_sum_le_cubic_bound a x) (LogarithmicEstimates_1.exists_integral_lift_of_integer A₁ x) (LogarithmicEstimates_1.pow_le_pow_of_exponent_bound C A₁ a x)
      (LogarithmicEstimates_1.power_growth_estimate_of_le_pow C A₁ a x) (side - 4 * n) (side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n)
      (side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n) (side - 4 * n - n) (side - 4 * n - LogarithmicEstimates_1.integer_ring_criterion_of_saturation C * n - n - n)
      (LogarithmicEstimates_1.logarithmic_weight_2 a x) (LogarithmicEstimates_1.paired_theta_value C A₁ a x) (LogarithmicEstimates_1.exists_scaled_theta_polynomials C A₁ a x) (LogarithmicEstimates_1.logarithmic_error_1 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have complex_parameter_locus : LogarithmicEstimates_1.PowerScaleSeparation (c₀ + h_arg_11992 + h_arg_3851 + h_arg_7728 + h_arg_4573 + h_arg_2182 + h_arg_5781 + h_arg_6194 + h_arg_11457 + h_arg_14395 + h_arg_9893) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, h_loc_16353, hY, h_loc_480, h_loc_16118, hE, hρ, h_loc_21922, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |h_arg_12085| + |h_arg_10521| + |h_arg_1950| + |h_arg_6427| + |h_arg_8773| + |h_arg_9014| + |h_arg_3633| + |h_arg_6390| + |h_arg_8228| + |h_arg_3749| + |h_arg_2834| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨h_arg_5718, h_arg_8792, h_arg_7350, h_arg_12956, h_arg_13216, h_arg_3024, h_arg_6327, h_arg_6586, h_arg_2933, h_arg_4904, h_arg_7934, h_arg_4864, h_arg_1250, h_arg_11319, h_arg_10816, h_arg_13398, h_arg_9985, h_arg_5722, h_arg_9881, h_arg_8279, h_arg_6123, h_arg_1063⟩ := h_arg_13158 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_10521])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_6499, h_arg_4208, h_arg_2125, h_arg_4116⟩ := h_arg_468 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_1950])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_14500, h_arg_2555, h_arg_9036, h_arg_11371, h_arg_9432, h_arg_5577, h_arg_9105, h_arg_5278, h_arg_8974, h_arg_5421, h_arg_7583, h_arg_3302, h_arg_14223, h_arg_646⟩ := h_arg_1975 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_6427])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_8444, h_arg_6509, h_arg_10866, h_arg_9055, h_arg_8236, h_arg_2995, h_arg_5795, h_arg_14830, h_arg_7926⟩ := h_arg_1524 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_8773])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_12596, h_arg_9119, h_arg_13720, h_arg_2055, h_arg_6121, h_arg_7663, h_arg_5185, h_arg_3202, h_arg_8744⟩ := h_arg_14438 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_9014])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_10199, h_arg_13729, h_arg_920, h_arg_2641, h_arg_3584, h_arg_9130, h_arg_174, h_arg_2749⟩ := h_arg_2309 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_3633])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_2017, h_arg_1492, h_arg_10296⟩ := h_arg_5227 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_6390])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_14416, h_arg_7058, h_arg_8036, h_arg_3813, h_arg_4999⟩ := h_arg_6842 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_8228])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_8355, h_arg_284, h_arg_12200, h_arg_3964⟩ := h_arg_12378 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_3749])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus
  obtain ⟨h_arg_9534, h_arg_12931, h_arg_11878, h_arg_8726, h_arg_8897, h_arg_11995⟩ := h_arg_6938 x (hle _ (by linarith [habs h_arg_12085, habs h_arg_10521, habs h_arg_1950, habs h_arg_6427, habs h_arg_8773, habs h_arg_9014, habs h_arg_3633, habs h_arg_6390, habs h_arg_8228, habs h_arg_3749, habs h_arg_2834, le_abs_self h_arg_2834])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ complex_parameter_locus

  exact
    { one_le_x := h_arg_5718
      hundred_le_thirtieth_power := h_arg_8792
      scale_pow_le_2 := h_arg_7350
      clog := h_arg_12956
      mul_log_le_rpow_div := h_arg_13216
      half_le_radius := h_arg_3024
      succ_rank_le_scale := h_arg_6327
      valuation_condition_mul_right := h_arg_6586
      nat_abs_le_level_bound := h_arg_2933
      rpow_neg_le_tenth := h_arg_4904
      kappa_eq_ceil_inv_sq := h_arg_7934
      initial_index_nonpos := h_arg_4864
      initial_index_pos := h_arg_1250
      log_scale_bounds_2 := LogarithmicScaleBounds_1.logarithmic_scale_bounds_1 h_arg_6499
      eight_le_level := h_arg_14500
      period_index_le_exp := h_arg_10199
      side_log_le_bound := h_arg_2555
      volume_le_two_pow_side := h_arg_8444
      eta_le_side_log_inv_cube := h_arg_6509
      transform_relation_coeffs := h_arg_2641
      total_degree_le := h_arg_11319
      epsilon_le_one_div_hundred := h_arg_10816
      valuation_le_one_of_integral_model := h_arg_13398
      hundred_le_u_of_scale_separation := h_arg_9985
      root_submonoid_le := h_arg_5722
      logarithmic_scale_bounds := LogarithmicScaleBounds_1.logarithmic_scale_bounds_1 h_arg_4208
      constant_le_scale := h_arg_9036
      inv_rpow_le_scale := h_arg_11371
      side_eq := h_arg_10866
      weighted_dyadic_le_two_pow_side := h_arg_9055
      side_log_le_scale := h_arg_9432
      volume_le_two_pow_eq_prime := h_arg_8236
      product_le_two_pow := h_arg_2995
      ratio_pow_le_two_pow_first := h_arg_5795
      size_le_two_pow_first := h_arg_14830
      R₁ := h_arg_5577
      D₁ := h_arg_3584
      error_le_neg_three_fifths := h_arg_8355
      mul_epsilon_add_error_le_one := h_arg_9881
      rpow_le_side_remainder := h_arg_14416
      logarithmic_scale_bounds_2 := LogarithmicScaleBounds_1.logarithmic_scale_bounds_1 h_arg_2125
      exp_neg_le_primary_scale := h_arg_9105
      pow_le_index_1 := h_arg_5278
      N'_le := h_arg_13729
      first_pow_mul_le_eq_prime := h_arg_12596
      secondary_pow_mul_le_eq_prime := h_arg_9119
      refined_pow_mul_le_first := h_arg_13720
      refined_pow_mul_le_secondary := h_arg_2055
      third_pow_mul_le_refined := h_arg_6121
      volume_le_two_pow_third := h_arg_7663
      eq_prime_le_secondary_add_dim := h_arg_5185
      eq_prime_log_le_primary_scale := h_arg_8974
      eta_le_eq_log_inv_cube := h_arg_7926
      R₂ := h_arg_5421
      D₂ := h_arg_2017
      error_le_half_decay := h_arg_284
      weighted_degree_le_total_degree_mul := h_arg_9534
      weighted_error_le_dim_sq := h_arg_12931
      rpow_le_dim_remainder := h_arg_7058
      large_rpow := h_arg_8279
      rescaled_log_bounds := LogarithmicScaleBounds_1.logarithmic_scale_bounds_1 h_arg_4116
      exp_neg_le_secondary_scale := h_arg_7583
      third_pow_mul_le_secondary := h_arg_3202
      size_le_two_pow_third := h_arg_8744
      secondary_log_le_scale := h_arg_3302
      R₃ := h_arg_14223
      D₃ := h_arg_1492
      combined_scale_sq_le_count := h_arg_646
      count_le_time := h_arg_920
      weighted_count_bound := h_arg_10296
      count_error_le_decay := h_arg_12200
      log_error_le_one := h_arg_11878
      log_margin_le := h_arg_8036
      scaled_count_le_rpow := h_arg_9130
      iterated_bound_le_energy := h_arg_4999
      sqrt_mul_log_le := h_arg_1063
      scaled_error_le_neg_pow := h_arg_3964
      sq_mul_succ_le_linear := h_arg_6123
      half_le_remainder := h_arg_3813
      delta_error_bound := h_arg_8897
      total_error_le_rpow := h_arg_11995
      weighted_count_le_rpow := h_arg_174
      count_error_le_inv_sqrt := h_arg_2749
      epsilon_error_bound := h_arg_8726 }

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
