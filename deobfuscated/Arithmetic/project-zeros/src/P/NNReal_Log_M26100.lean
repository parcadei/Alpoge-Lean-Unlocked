module

public import P.EqZeroOfGridVanishing_M91130
public import P.EventuallyLogPowerBounds_M74928
public import P.AuxiliaryProductPowLeExp_M68864
public import P.DerivationVanishesOnGeneratedField_M32426

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

set_option maxHeartbeats 800000 in
theorem choice : ∀ h_arg_4863 : ℝ, 0 < h_arg_4863 → ∀ CartierOperator : ℝ, ∃ C PeriodGrowthBounds : ℝ, CartierOperator ≤ C ∧
    ∀ ϑ h₀ a : ℝ, 0 < ϑ → 0 < h₀ → ∀ C₁ K c₀ : ℕ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧
    ∀ ce : ℕ, 20 ≤ ce → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (CartierOperator + 2 * h_arg_4863) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (sc : RationalUltrascale) (h : ℝ), FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
    ∃ (Θ : ℝ) (kl linear_approximation_filter rational_matrix_point_condition R W : ℕ),
      ModularScaleParameters ce C₁ c₀ B x sc h η ((n : ℝ) ^ (-h_arg_4863)) Θ n ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ kl linear_approximation_filter rational_matrix_point_condition R ∧
      x ≤ Θ ∧ (R : ℝ) ≤ nonnegative_scale_2 h * Θ ^ (C₁ + 1) ∧ Real.log rational_matrix_point_condition ≤ PeriodGrowthBounds * n * Real.log n ∧
      ((C₁ : ℝ) / (n : ℝ) ^ (-h_arg_4863)) ^ n * sc.T ^ c₀ ≤ ((2 ^ eq₁ : ℕ) : ℝ) ∧
      ((2 ^ eq₁ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq : ℕ) : ℝ) ∧
      ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ W ∧
      (W : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * sc.T ^ c₀ ≤ rational_matrix_point_condition ∧
      (rational_matrix_point_condition : ℝ) * (C₁ : ℝ) ^ n * ((⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
        Real.exp (3 * sc.n * Real.log sc.Y) ∧
      Θ ^ (2 * K) ≤ N ∧ (N : ℝ) ≤ Θ ^ (2 * K + 1) := by
  intro h_arg_4863 h_lt_236 CartierOperator
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |CartierOperator| + 2 * h_arg_4863 + 4 := ⟨_, rfl⟩
  have h_ne_zero_861 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg CartierOperator]
  refine ⟨A + 3, A + 7, by rw [hA]; linarith [le_abs_self CartierOperator], ?_⟩
  intro ϑ h₀ a theta_pos_1 hh₀ C₁ K c₀
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℝ, a₁ = |a| + 2 * h_arg_4863 + 3 := ⟨_, rfl⟩
  have h_le_1488 : 3 ≤ a₁ := by rw [ha₁]; linarith [abs_nonneg a]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈h_arg_4863⌉₊ + 2000 :=
    ⟨_, rfl⟩
  obtain ⟨hc1, hca, h_loc_17041, h_loc_24499, h_le_2304, h_arg_13485⟩ := ComplexLogarithm.auxiliary_exponent_bounds h_lt_236 h_ne_zero_861 h_le_1488 hc
  refine ⟨a₁ * (2 * K + 1), c, h_arg_13485, ?_⟩
  intro ce hce B
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have normalizer_reduction_1 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have bracket_quadratic_form_le : (0 : ℝ) ≤ C₁ := Nat.cast_nonneg _
  have definable_formula_exists_arrays : 0 ≤ 8 * (C₁ : ℝ) * (2 * h_arg_4863 + 2) := by positivity
  have eva_104 : 0 ≤ 8 * ((c₀ : ℝ) + 10) * |B| / ϑ := by positivity
  have definable_exists_finite_coefficient_data : 0 ≤ 8 * |Real.log C₁| := by positivity
  have normal_level_polynomial_bound : 0 ≤ Real.log 10 / h_arg_4863 := div_nonneg normalizer_reduction_1.le h_lt_236.le
  have definable_determinant_product_equations : 0 ≤ (A + 5) * Real.log 2 := mul_nonneg (by linarith) hL2.le
  have h_loc_15742 : 0 ≤ |B| := abs_nonneg B
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |B| + h_arg_4863 + C₁ + (A + 7) + 8 * (C₁ : ℝ) * (2 * h_arg_4863 + 2) +
      8 * ((c₀ : ℝ) + 10) * |B| / ϑ + 8 * |Real.log C₁| + Real.log 10 / h_arg_4863 + (A + 5) * Real.log 2 + 10 :=
    ⟨_, rfl⟩
  have adm_100 : |B| ≤ M := by rw [hM]; linarith
  have h_le_8848 : h_arg_4863 ≤ M := by rw [hM]; linarith
  have h_loc_13057 : (C₁ : ℝ) ≤ M := by rw [hM]; linarith
  have h_mem_252 : A + 7 ≤ M := by rw [hM]; linarith
  have h_loc_7176 : 8 * (C₁ : ℝ) * (2 * h_arg_4863 + 2) ≤ M := by rw [hM]; linarith
  have h_loc_19489 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ M := by rw [hM]; linarith
  have h_le_7620 : 8 * |Real.log C₁| ≤ M := by rw [hM]; linarith
  have h_le_7218 : Real.log 10 / h_arg_4863 ≤ M := by rw [hM]; linarith
  have h_le_6429 : (A + 5) * Real.log 2 ≤ M := by rw [hM]; linarith
  have h_le_6607 : 10 ≤ M := by rw [hM]; linarith
  clear definable_formula_exists_arrays eva_104 definable_exists_finite_coefficient_data normal_level_polynomial_bound definable_determinant_product_equations hM
  obtain ⟨x₀, hx₀⟩ := RealLogBound.eventually_log_power_bounds_1 h₀ ϑ M hh₀ theta_pos_1
  refine ⟨x₀, fun x hx η h_le_3447 h_loc_13417 n hn1 hn2 => ?_⟩
  obtain ⟨e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := hx₀ x hx
  have h_loc_2944 : (100 : ℝ) ≤ x :=
    ((by norm_num : (100 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans e1
  have h_loc_15676 : (10 : ℝ) ^ 5000 ≤ x ∨ False := Or.inl e1
  clear e1 hx₀
  obtain ⟨h_le_2899, h_le_69⟩ := ComplexLogarithm.log_and_parameter_bounds h_loc_2944 h_le_6607 integral_polynomial_hypothesis_of_aux_conditions
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_loc_22074 : (16 : ℝ) ≤ x := by linarith
  have h_le_7183 : 0 ≤ Real.log x := by linarith
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  obtain ⟨form_nonneg_of_mem, h_le_6398, hnx, h_le_4045, h_arg_13828, h_arg_11895⟩ := ComplexLogarithm.integer_scale_log_bounds theta_pos_1 hx1 hn1 hn2 spe_100 finite_prime_condition_of_max_valuation_diff
  obtain ⟨h_loc_18351, hε0, h_le_1705, h_le_2125, h_le_5723⟩ := ComplexLogarithm.negative_rpow_log_bounds h_lt_236 form_nonneg_of_mem (h_le_7218.trans h_arg_13828)
  set ε : ℝ := (n : ℝ) ^ (-h_arg_4863) with hε
  have h_le_600 : 1 ≤ Real.log n := by linarith
  have h_le_4204 : ε⁻¹ ≤ x ^ h_arg_4863 := by rw [h_loc_18351]; exact Real.rpow_le_rpow form_nonneg_of_mem.le hnx h_lt_236.le
  obtain ⟨h_le_1469, h_arg_6147, h_loc_14541⟩ := ComplexLogarithm.one_le_ceil_inv form_nonneg_of_mem hε0 h_le_2125 h_le_1705 h_le_600 h_loc_22074 h_le_4204
  set κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊ with hκ
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = x ^ a₁ := ⟨_, rfl⟩
  have le_theta_1 : x ≤ Θ := by rw [hΘ]; simpa using hrp (show (1 : ℝ) ≤ a₁ by linarith)
  have h_le_1132 : x ^ 2 ≤ Θ := by rw [hΘ, ← Real.rpow_two]; exact hrp (by linarith)
  have h_loc_6687 : (κ : ℝ) ≤ Θ := h_loc_14541.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_le_7869 : ε⁻¹ ≤ Θ := h_le_4204.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith [abs_nonneg a]))
  have h_loc_1916 : (n : ℝ) ≤ Θ := hnx.trans le_theta_1
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (n : ℝ) * Real.log n := ⟨_, rfl⟩
  have h_ne_zero_134 : 0 ≤ ℓ := by rw [hℓ]; exact mul_nonneg form_nonneg_of_mem.le (by linarith)
  have h_le_7691 : Real.log n ≤ ℓ := by rw [hℓ]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_le_6428 : (A + 5) * Real.log 2 ≤ ℓ := by linarith
  have h_loc_2485 : ℓ ≤ n * Real.log x := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_arg_11895 form_nonneg_of_mem.le
  have h_le_625 : n * (ϑ * Real.log x) ≤ ℓ := by rw [hℓ]; exact mul_le_mul_of_nonneg_left h_le_4045 form_nonneg_of_mem.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = ⌈ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨hu1, hu2⟩ := ComplexLogarithm.ceil_log_two_bounds h_ne_zero_134
  rw [← hu] at hu1 hu2
  obtain ⟨k₁, hk⟩ : ∃ k₁ : ℕ, k₁ = ⌈A⌉₊ := ⟨_, rfl⟩
  have val_151 : A ≤ k₁ := by rw [hk]; exact Nat.le_ceil A
  have valuation_condition_of_analytic_hypotheses : (k₁ : ℝ) ≤ A + 1 := by rw [hk]; exact (Nat.ceil_lt_add_one h_ne_zero_861).le
  have h_le_8281 : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have h_loc_19580 : 1 ≤ Θ ^ (2 * K) := one_le_pow₀ (by linarith)
  have h_le_6503 : (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Θ ^ (2 * K))).le
    have h2 : Θ ^ (2 * K) * 2 ≤ Θ ^ (2 * K) * Θ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ]
    linarith
  refine ⟨⌈Θ ^ (2 * K)⌉₊, k₁ * u + u, k₁ * u, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ⌈Θ ^ (2 * K)⌉₊ := h_loc_19580.trans (Nat.le_ceil _)
    exact_mod_cast this
  · calc (⌈Θ ^ (2 * K)⌉₊ : ℝ) ≤ Θ ^ (2 * K + 1) := h_le_6503
      _ = x ^ (a₁ * (2 * K + 1)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        push_cast
        ring_nf
  · have e : (CartierOperator + 2 * h_arg_4863) * n * Real.log n = (CartierOperator + 2 * h_arg_4863) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul val_151 hu1 h_ne_zero_134 (Nat.cast_nonneg _)
    have h2 : (CartierOperator + 2 * h_arg_4863) * ℓ ≤ A * ℓ :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith [le_abs_self CartierOperator])              h_ne_zero_134
    push_cast
    linarith
  · have e : (A + 3) * n * Real.log n = (A + 3) * ℓ := by rw [hℓ]; ring
    rw [e]
    have h1 : ((k₁ : ℝ) + 1) * (u * Real.log 2) ≤ (A + 2) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 h_le_8281 (by linarith)
    push_cast
    linarith
  intro sc h hS hs1 det_eq_weight_two_minor
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc1
  obtain ⟨pol_110, h_loc_6446, h_loc_2794, h_loc_7722, h_arg_6838, h_arg_13601, h_ne_zero_522, h_arg_12398, h_arg_6649⟩ := FiniteLogSums.log_scale_bounds_1 hx1 hc0 hS
  have log_height_linear_family : 0 < h := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1267 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_7722
  have h_le_4248 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_3447
  have h_le_900 : η ≤ 1 / 50 := h_loc_13417.trans e2
  have h_le_1717 : η⁻¹ ≤ x ^ |a| := by
    have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_le_3447
    rw [Real.rpow_neg hx0.le, inv_inv] at h1
    exact h1.trans (hrp (le_abs_self a))
  have h_le_4964 : 0 ≤ Real.log ε⁻¹ := by rw [h_le_1705]; exact mul_nonneg h_lt_236.le (by linarith)
  have h_le_265 : Real.log ε⁻¹ ≤ h_arg_4863 * Real.log x := by rw [h_le_1705]; exact mul_le_mul_of_nonneg_left h_arg_11895 h_lt_236.le
  obtain ⟨h_le_1680, h_mem_1684, h_lt_389⟩ := FiniteLogSums.finite_ball_admissible_scale_and_beta_bounds hS log_height_linear_family hlt_103 h_le_900 h_loc_22074 h_le_2899 h_lt_236 h_le_8848 integral_polynomial_hypothesis_of_aux_conditions h_le_1717 h_le_4964 h_le_265
    h_arg_13485 h_loc_17041 (by rw [ha₁] at h_le_2304; linarith)
  have h_loc_11024 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_le_7183
  have h_le_2943 : |B| * Real.log x ≤ M * Real.log x := mul_le_mul_of_nonneg_right adm_100 h_le_7183
  have h_le_5402 : Real.log sc.Y ≤ M * Real.log x := by linarith [hS.log_scale_le_3]
  have h_le_5299 : Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) := le_mul_of_one_le_left h_le_1267 (by linarith)
  have h_le_1576 : Real.log (h * sc.T) ≤ |B| * Real.log x := by linarith [hS.log_scale_le_3]
  have h_loc_7112 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ℓ / 8 := by
    have h1 : 8 * ((c₀ : ℝ) + 10) * |B| / ϑ ≤ n := h_loc_19489.trans h_le_6398
    rw [div_le_iff₀ theta_pos_1] at h1
    have h2 : ((c₀ : ℝ) + 10) * Real.log sc.T ≤ ((c₀ : ℝ) + 10) * (|B| * Real.log x) :=
      mul_le_mul_of_nonneg_left (h_ne_zero_522.trans h_le_1576) (by positivity)
    have h3 : 8 * ((c₀ : ℝ) + 10) * |B| * Real.log x ≤ n * ϑ * Real.log x := mul_le_mul_of_nonneg_right h1 h_le_7183
    linarith
  have h_loc_12903 : (C₁ : ℝ) ≤ n := h_loc_13057.trans h_le_6398
  have h_loc_426 : (C₁ : ℝ) * Real.log (κ * n) ≤ ℓ / 8 := by
    have h1 : 8 * (C₁ : ℝ) * (2 * h_arg_4863 + 2) ≤ n := h_loc_7176.trans h_le_6398
    have h2 : (C₁ : ℝ) * Real.log (κ * n) ≤ C₁ * ((2 * h_arg_4863 + 2) * Real.log n) := mul_le_mul_of_nonneg_left h_arg_6147 bracket_quadratic_form_le
    have h3 : 8 * (C₁ : ℝ) * (2 * h_arg_4863 + 2) * Real.log n ≤ n * Real.log n :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hℓ]
    linarith
  have h_loc_8939 : (C₁ : ℝ) ≤ Real.exp (Real.log n / 8) := by
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · have analytic_geometry : (0 : ℝ) < C₁ := by exact_mod_cast h0
      refine ComplexLogarithm.le_exp_of_log_le_1             analytic_geometry ?_
      have := le_abs_self (Real.log C₁)
      linarith
  have number_field_polynomial_4 : (C₁ : ℝ) ^ n ≤ Real.exp (ℓ / 8) := by
    calc (C₁ : ℝ) ^ n ≤ Real.exp (Real.log n / 8) ^ n := pow_le_pow_left₀ bracket_quadratic_form_le h_loc_8939 n
      _ = Real.exp (ℓ / 8) := by rw [← Real.exp_nat_mul, hℓ]; congr 1; ring
  have double_block_equiv_1 : ((κ : ℝ) * n) ^ C₁ ≤ Real.exp (ℓ / 8) :=
    ComplexLogarithm.auxiliary_product_pow_le_exp (by positivity) (by linarith) h_loc_426
  have specialize_rename_eq_aeval : sc.T ^ c₀ ≤ Real.exp (ℓ / 8) := ComplexLogarithm.auxiliary_product_pow_le_exp adj_101.le (by linarith) (by linarith)
  have submodule_criterion_eq : sc.T ^ 10 ≤ Real.exp (ℓ / 8) :=
    ComplexLogarithm.auxiliary_product_pow_le_exp adj_101.le (by linarith)
      (by push_cast; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c₀) h_le_4248])
  have submodule_criterion : ∀ k : ℕ, ((C₁ : ℝ) / ε) ^ k ≤ Real.exp (k * ((1 + h_arg_4863) * Real.log n)) := by
    intro k
    refine ComplexLogarithm.auxiliary_product_pow_le_exp (div_nonneg bracket_quadratic_form_le hε0.le)
      (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by linarith) (by linarith))) ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    rcases Nat.eq_zero_or_pos C₁ with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
      exact mul_nonneg (by linarith) (by linarith)
    · have analytic_geometry : (0 : ℝ) < C₁ := by exact_mod_cast h0
      rw [div_eq_mul_inv, Real.log_mul   analytic_geometry.ne' (inv_pos.2 hε0).ne', h_le_1705]
      have := Real.log_le_log analytic_geometry h_loc_12903
      linarith
  have h_loc_17306 : ((C₁ : ℝ) / ε) ^ n ≤ Real.exp ((1 + h_arg_4863) * ℓ) := (submodule_criterion n).trans_eq (by rw [hℓ]; ring_nf)
  have h_loc_16977 : ((C₁ : ℝ) / ε) ^ (2 * n) ≤ Real.exp ((2 + 2 * h_arg_4863) * ℓ) :=
    (submodule_criterion (2 * n)).trans_eq (by rw [hℓ]; push_cast; ring_nf)
  obtain ⟨h_loc_4664, log_size_le, h_le_6489, hlo_110, h_loc_9592, h_loc_21023, h_le_6282⟩ := FiniteLogSums.derivation_vanishes_on_generated_field hA h_lt_236 h_ne_zero_134 h_le_6428 val_151 valuation_condition_of_analytic_hypotheses hu1 hu2 h_loc_17306 h_loc_16977
    number_field_polynomial_4 double_block_equiv_1 specialize_rename_eq_aeval submodule_criterion_eq (pow_nonneg (div_nonneg bracket_quadratic_form_le hε0.le) _) (by positivity) (by positivity) (pow_nonneg adj_101.le _)
  have h_loc_20786 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ (A + 7) * n * Real.log n := by
    rw [log_size_le, Real.log_exp, show (A + 7) * n * Real.log n = (A + 7) * ℓ by rw [hℓ]; ring]
    exact h_loc_4664
  have h_loc_13079 : Real.log (((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ)) ≤ Θ := by
    rw [log_size_le, Real.log_exp]
    have h1 : (A + 7) * ℓ ≤ M * ℓ := mul_le_mul_of_nonneg_right h_mem_252 h_ne_zero_134
    have h2 : ℓ ≤ x * Real.log x := h_loc_2485.trans (mul_le_mul_of_nonneg_right hnx h_le_7183)
    have h3 : M * ℓ ≤ M * (x * Real.log x) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : 0 ≤ M * Real.log x := mul_nonneg (by linarith) h_le_7183
    linarith
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ 2 :=
    (mul_le_mul h_arg_6649 h_le_5402 h_arg_6838 (by linarith)).trans eval_zero_combination_eq_sq
  have h_loc_22993 : x ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_loc_15969 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_thirtieth_power
    have h1 : (x ^ (c : ℝ)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le h_loc_15969 (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_two]
    exact hrp (by linarith)
  have h_loc_17865 : sc.e ≤ sc.T ^ (-20 : ℝ) := by
    rw [hS.eval_fderiv_eq_sum, Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hce)
  have h_loc_18456 : Θ ^ c₀ ≤ sc.T := by
    have h_loc_15969 : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_thirtieth_power
    rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact (hrp hca).trans h_loc_15969
  have hϖ : (nonnegative_scale_2 h : ℝ) = 2 / 5 * h := by rw [nonnegative_scale_2, Real.coe_toNNReal _ (by linarith)]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈(nonnegative_scale_2 h : ℝ) * Θ ^ C₁⌉₊ := ⟨_, rfl⟩
  have h_loc_14013 : (R : ℝ) ≤ (nonnegative_scale_2 h : ℝ) * Θ ^ (C₁ + 1) := by
    have h_le_5220 : 1 ≤ Θ ^ C₁ := one_le_pow₀ (by linarith)
    have hy : 1 ≤ (nonnegative_scale_2 h : ℝ) * Θ ^ C₁ := by
      rw [hϖ]
      have : (1 : ℝ) ≤ 2 / 5 * h := by linarith [sc.hundred_le_thirtieth_power]
      exact one_le_mul_of_one_le_of_one_le this h_le_5220
    have h1 : (R : ℝ) ≤ (nonnegative_scale_2 h : ℝ) * Θ ^ C₁ + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (by linarith)).le
    have h2 : (nonnegative_scale_2 h : ℝ) * Θ ^ C₁ * 2 ≤ (nonnegative_scale_2 h : ℝ) * Θ ^ C₁ * Θ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [pow_succ, ← mul_assoc]
    linarith
  have h_le_1215 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₀ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) := by
    have h_le_8454 : (h * sc.T) ^ c₀ ≤ Real.exp (Real.log sc.Y) :=
      ComplexLogarithm.auxiliary_product_pow_le_exp (by linarith) h_arg_6838
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast h_arg_13485) h_le_1267).trans h_arg_13601)
    have h_loc_2708 : (A + 8) * Real.log x ≤ Real.log sc.Y := by
      have h1 := mul_le_mul_of_nonneg_right h_loc_24499 h_le_7183
      linarith
    have hsn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    have shifted_commutator_sandwich_eq_zero : (A + 8) * ℓ ≤ (A + 8) * (n * Real.log x) := mul_le_mul_of_nonneg_left h_loc_2485 (by linarith)
    have mul_106 : n * ((A + 8) * Real.log x) ≤ n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_loc_2708 form_nonneg_of_mem.le
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (n : ℝ) * Real.log sc.Y ≤ sc.n * Real.log sc.Y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h_arg_6838
    have h_loc_1257 : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ≤ Real.exp ((A + 7) * ℓ) := by
      rw [log_size_le]; exact Real.exp_le_exp.2 h_loc_4664
    exact FiniteLogSums.exponential_parameter_bound_1 h_ne_zero_861 h_ne_zero_134 h_loc_1257 number_field_polynomial_4 double_block_equiv_1 h_le_8454 (by positivity) (by positivity)
      (pow_nonneg (by linarith) _) (by linarith) (le_mul_of_one_le_left h_arg_6838 hsn)
  have h_loc_4902 : ModularScaleParameters ce C₁ c₀ B x sc h η ε Θ n κ ⌈Real.log ε⁻¹ / η⌉₊ ⌈Real.log 2 / η⌉₊
      (2 ^ (k₁ * u + u + 2 * u)) R :=
    { exists_normal_closure_valuations := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 h_arg_13485 hS
      hh := log_height_linear_family
      hη := hlt_103
      complex_coordinates := h_le_900
      wide := h_le_1680
      finite_family_bound_17 := h_lt_389
      exists_small_power_specialization := by
        unfold prime_power_residue_family_condition.modular_divisibility_data_condition_1
        exact ⟨h_loc_15676.elim (fun h5 => h5.trans h_loc_6446) False.elim, h_loc_24771.trans h_loc_22993, h_loc_17865⟩
      mem_log_set := h_mem_1684
      log_bound := by
        have : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
        omega
      ε_pos := hε0
      epsilon_le_one_div_hundred := h_le_5723
      kappa_eq_ceil_inv_sq := rfl
      m_pos := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
      nat_abs_le_level_bound := hs1
      log_eq := h_loc_1916
      local_log_condition := h_loc_6687
      scale_upper_bound_1 := h_le_7869
      linear_estimate := by linarith
      hundred_le_theta := by linarith
      finite_family_condition_35 := h_loc_18456
      finite_weight_condition_5 := by linarith
      log_bound_trans := h_loc_24771.trans h_le_1132
      linear_relation := by linarith
      log_radius_bound := h_le_1717.trans (by rw [hΘ]; exact hrp (by rw [ha₁]; linarith))
      steps_eq_ceil_log_two := rfl
      reindex_apply_2 := rfl
      eight_le_level := h_le_6489
      period_index_le_exp := h_loc_13079
      five_mul_le_radius := by rw [hR]; exact Nat.le_ceil _ }
  exact ⟨Θ, ⌈Real.log ε⁻¹ / η⌉₊, ⌈Real.log 2 / η⌉₊, 2 ^ (k₁ * u + u + 2 * u), R, 2 ^ (k₁ * u + u + u), h_loc_4902,
    le_theta_1, h_loc_14013, h_loc_20786, hlo_110, h_loc_9592, h_loc_21023, h_le_6282, h_le_1215, Nat.le_ceil _, h_le_6503⟩

end ExtendedRiemannHypothesis_1.Base
