module
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

namespace NonnegativeLogarithm

theorem rpow_le_pow_of_exponent_le {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem ceil_le_two_mul_1 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem exp_le_pow_mul_exp {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (h_le_3447 : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have exh_100 : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, exh_100, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 h_le_3447
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end NonnegativeLogarithm

theorem uniform_chain_bound_of_log_scale : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (h_arg_10458 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ h_arg_10458) ∧
      (C ≤ h_arg_14000) ∧
      ((x ^ (-A₁))⁻¹ ≤ h_arg_14000) ∧
      (side * Real.log 2 ≤ h_arg_14000) ∧
      (h_arg_10458 ^ C * (N₀ * κ : ℕ) ≤ h_arg_14000) ∧
      (Real.exp (-(k₀ * η)) ≤ h_arg_2544) ∧
      (h_arg_2544 ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ h_arg_2544) ∧
      (h_arg_14000 ^ C ≤ h_arg_2544) ∧
      (Real.exp (-(k₀ * η)) ≤ h_arg_11184) ∧
      (eq₂ * Real.log 2 ≤ h_arg_11184) ∧
      (h_arg_2544 ^ C * N' ≤ h_arg_11184) ∧
      ((10 * (h_arg_2544 ^ C * N') + h_arg_11184 ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun bounded_weighted_family_estimate _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have h_loc_2944 : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨h_arg_8937, h12, h23, neg_three_quarters_lt_im, -, h_loc_9360, -, h_le_1469, -, -, -, -, -, h_le_8100, -, -, -, -, h_loc_16694, -⟩ :=
    hx₀ x hx0 η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
  have hxpos : 0 < x := by linarith
  have h_loc_22292 : 100 ≤ h_arg_10458 := h_loc_2944.trans h_arg_8937
  have h_le_4600 : 100 ≤ h_arg_14000 := h_loc_22292.trans h12
  have h_le_618 : 100 ≤ h_arg_2544 := h_le_4600.trans h23
  have h_lt_1314 : 0 < h_arg_10458 := by linarith
  have h_lt_737 : 0 < h_arg_2544 := by linarith
  have hA₁ : 20 ≤ A₁ := h0.twenty_le_scale
  have hC : 1 ≤ C := h0.one_le_constant
  have hK : C + 2 * A₁ + 30 ≤ (transfer_of_algebraic_independent_images C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [transfer_of_algebraic_independent_images]
    push_cast
    linarith
  have e2 : h_arg_14000 = h_arg_10458 ^ transfer_of_algebraic_independent_images C A₁ := by rw [hw.log_parameter_eq, hw.log_value_eq, paired_theta_value]
  have spe_100 : h_arg_2544 = h_arg_14000 ^ transfer_of_algebraic_independent_images C A₁ := by rw [hw.log_scale_eq, hw.log_parameter_eq, exists_scaled_theta_polynomials]
  have finite_prime_condition_of_max_valuation_diff : h_arg_11184 = h_arg_2544 ^ (30 * transfer_of_algebraic_independent_images C A₁) := by rw [hw.log_parameter_eq_1, hw.log_scale_eq, logarithmic_error_1]
  have h_loc_5194 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_lt_780 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_20230 : (side : ℝ) * Real.log 2 ≤ h_arg_10458 := by
    have := mul_le_mul_of_nonneg_left h_loc_5194 (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have h_loc_13984 : eq₂ ≤ side := by rw [hw.shift_eq_sub]; exact (Nat.sub_le _ _).trans heq
  have aev_102 : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ h_arg_10458 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h_lt_780).trans h_loc_20230
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have h_le_8383 : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.kappa_eq_ceil_inv_sq, exists_integral_lift_of_integer, hy]
    exact Nat.le_ceil _
  have h_le_1871 : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.kappa_eq_ceil_inv_sq, exists_integral_lift_of_integer, hy]
    exact NonnegativeLogarithm.ceil_le_two_mul_1 (by nlinarith)
  have h_le_3034 : h_arg_10458 ^ 25 ≤ N₀ := by
    rw [hw.modulus_eq_prod, degree_sum_le_cubic_bound, ← hw.log_value_eq]
    exact Nat.le_ceil _
  have h_le_3723 : 1 ≤ h_arg_10458 ^ 25 := one_le_pow₀ (by linarith)
  have h_le_4236 : (N₀ : ℝ) ≤ 2 * h_arg_10458 ^ 25 := by
    rw [hw.modulus_eq_prod, degree_sum_le_cubic_bound, ← hw.log_value_eq]
    exact NonnegativeLogarithm.ceil_le_two_mul_1 h_le_3723
  have h_le_1329 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_1469
  have h_loc_2085 : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have h_loc_21632 : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_loc_2085]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_le_6286 : h_arg_10458 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [h_loc_2085]
    exact h_le_3034.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_le_1329)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ h_arg_14000 := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.log_bound_6
  have h_le_3447 : η ≤ 1 :=
    h0.scale_eq_4.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-(k₀ * η)) ≤ h_arg_2544 := by
    have := NonnegativeLogarithm.exp_le_pow_mul_exp (by linarith) hη h_le_3447 hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ h_arg_10458 ^ A₁ := Real.rpow_le_rpow hxpos.le h_arg_8937 (by linarith)
  have h_loc_24253 : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have wed_100 : 0 ≤ h_arg_10458 ^ C := Real.rpow_nonneg h_lt_1314.le _
  have hw' : 0 ≤ h_arg_10458 ^ A₁ := Real.rpow_nonneg h_lt_1314.le _
  have h_loc_24811 : (κ : ℝ) ≤ 2 * (h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁) := by
    have := pow_le_pow_left₀ h_loc_24253 hu 2
    rw [sq (h_arg_10458 ^ A₁)] at this
    linarith
  have abv_100 : h_arg_10458 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ h_arg_14000 := by
    have ten_101 : h_arg_10458 ^ (C + A₁ + A₁ + 27) = h_arg_10458 ^ C * h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁ * h_arg_10458 ^ (27 : ℕ) := by
      rw [Real.rpow_add h_lt_1314, Real.rpow_add h_lt_1314, Real.rpow_add h_lt_1314,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_loc_2751 : (4 : ℝ) ≤ h_arg_10458 ^ 2 := by nlinarith
    have height_bound_prod : (N₀ : ℝ) * κ ≤ (2 * h_arg_10458 ^ 25) * (2 * (h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁)) :=
      mul_le_mul h_le_4236 h_loc_24811 (Nat.cast_nonneg _) (by linarith)
    rw [h_loc_2085, e2]
    calc h_arg_10458 ^ C * ((N₀ : ℝ) * κ) ≤ h_arg_10458 ^ C * ((2 * h_arg_10458 ^ 25) * (2 * (h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁))) :=
          mul_le_mul_of_nonneg_left height_bound_prod wed_100
      _ = 4 * (h_arg_10458 ^ 25 * (h_arg_10458 ^ C * h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁)) := by ring
      _ ≤ h_arg_10458 ^ 2 * (h_arg_10458 ^ 25 * (h_arg_10458 ^ C * h_arg_10458 ^ A₁ * h_arg_10458 ^ A₁)) :=
          mul_le_mul_of_nonneg_right h_loc_2751
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg wed_100 hw') hw'))
      _ = h_arg_10458 ^ (C + A₁ + A₁ + 27) := by rw [ten_101]; ring
      _ ≤ h_arg_10458 ^ transfer_of_algebraic_independent_images C A₁ := NonnegativeLogarithm.rpow_le_pow_of_exponent_le (by linarith) (by linarith)
  have h_le_7960 : h_arg_2544 ^ (25 * C) ≤ N' := by
    rw [hw.auxiliary_index_eq, pow_le_pow_of_exponent_bound, ← hw.log_scale_eq]
    exact Nat.le_ceil _
  have h_loc_10886 : 1 ≤ h_arg_2544 ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * h_arg_2544 ^ (25 * C) := by
    rw [hw.auxiliary_index_eq, pow_le_pow_of_exponent_bound, ← hw.log_scale_eq]
    exact NonnegativeLogarithm.ceil_le_two_mul_1 h_loc_10886
  have h13 : h_arg_2544 ^ C * N' ≤ h_arg_11184 := by
    have h_le_6051 : 0 ≤ h_arg_2544 ^ C := Real.rpow_nonneg h_lt_737.le _
    have ten_101 : h_arg_2544 ^ (1 + C + 25 * C) = h_arg_2544 * (h_arg_2544 ^ C * h_arg_2544 ^ (25 * C)) := by
      rw [Real.rpow_add h_lt_737, Real.rpow_add h_lt_737, Real.rpow_one]
      ring
    rw [finite_prime_condition_of_max_valuation_diff]
    calc h_arg_2544 ^ C * (N' : ℝ) ≤ h_arg_2544 ^ C * (2 * h_arg_2544 ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le h_le_6051
      _ = 2 * (h_arg_2544 ^ C * h_arg_2544 ^ (25 * C)) := by ring
      _ ≤ h_arg_2544 * (h_arg_2544 ^ C * h_arg_2544 ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h_le_6051 (by linarith))
      _ = h_arg_2544 ^ (1 + C + 25 * C) := ten_101.symm
      _ ≤ h_arg_2544 ^ (30 * transfer_of_algebraic_independent_images C A₁) := NonnegativeLogarithm.rpow_le_pow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h_le_3817 : (10 * (h_arg_2544 ^ C * N') + h_arg_11184 ^ C) ^ 2 ≤ N'' := by
    rw [hw.count_eq_growth, power_growth_estimate_of_le_pow, ← hw.auxiliary_index_eq, ← hw.log_scale_eq, ← hw.log_parameter_eq_1]
    exact Nat.le_ceil _
  have hlo_156 : h_arg_14000 ^ C ≤ h_arg_2544 := by
    rw [spe_100]
    exact NonnegativeLogarithm.rpow_le_pow_of_exponent_le (by linarith only [h_le_4600]) (by linarith only [hK, hA₁])
  exact ⟨h_le_6286, h_loc_20230, h_loc_16694.trans (h_arg_8937.trans h12), h4, h_loc_20230.trans h12, abv_100, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_7960,
    (aev_102 eq' heq).trans (h12.trans h23), hlo_156, parabolic_lie_automorphism_exp_of_nilpotent_ad.trans neg_three_quarters_lt_im,
    (aev_102 eq₂ h_loc_13984).trans (h12.trans (h23.trans neg_three_quarters_lt_im)), h13, h_le_3817⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
