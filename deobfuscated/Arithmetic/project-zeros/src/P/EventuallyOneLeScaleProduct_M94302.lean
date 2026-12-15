module
public import P.PowerGrowthEstimateOfLePow_M84578

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

theorem eventually_one_le_scale_product : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    1 ≤ degree_sum_le_cubic_bound a x * exists_integral_lift_of_integer A₁ x * pow_le_pow_of_exponent_bound C A₁ a x * power_growth_estimate_of_le_pow C A₁ a x ∧
      ((degree_sum_le_cubic_bound a x * exists_integral_lift_of_integer A₁ x * pow_le_pow_of_exponent_bound C A₁ a x * power_growth_estimate_of_le_pow C A₁ a x : ℕ) : ℝ) ≤ x ^ relation_witness_weight C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.one_le_constant
  have hA : 20 ≤ A₁ := h.twenty_le_scale
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := determinant_equations_of_local_bounds a with h_arg_11181
  set K := transfer_of_algebraic_independent_images C A₁ with h_arg_5142
  have hb : 6 ≤ b := by
    simp only [h_arg_11181, determinant_equations_of_local_bounds]
    linarith [le_max_right a 4]
  have h_le_4171 : 30 ≤ K := by
    simp only [h_arg_5142, transfer_of_algebraic_independent_images]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast h_le_4171
  set s := C * b * (K : ℝ) ^ 3 with h_arg_4937
  have h_loc_1336 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have h_loc_5774 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_7069 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [h_arg_4937]
    nlinarith
  have det_eq_weight_two_minor : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_loc_5774 (by positivity)
      _ = s := by rw [h_arg_4937]
  have hs0 : 0 ≤ s := by rw [h_arg_4937]; positivity
  set w := x ^ s with h_arg_482
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with h_arg_13349
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have height_cons_one_le_sum : 0 ≤ v := by linarith
  have e1 : logarithmic_weight_2 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [logarithmic_weight_2, ← h_arg_11181]
    rw [Real.rpow_mul_natCast hx0]
  have spe_100 : exists_scaled_theta_polynomials C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [exists_scaled_theta_polynomials, paired_theta_value, logarithmic_weight_2, ← h_arg_11181, ← h_arg_5142]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have finite_prime_condition_of_max_valuation_diff : logarithmic_error_1 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show logarithmic_error_1 C A₁ a x = exists_scaled_theta_polynomials C A₁ a x ^ (30 * K) from rfl, spe_100, ← Real.rpow_mul_natCast hx0]
  have h_lt_723 : 0 < exists_scaled_theta_polynomials C A₁ a x := by rw [spe_100]; exact Real.rpow_pos_of_pos hxpos _
  have h_loc_8819 : 0 < logarithmic_error_1 C A₁ a x := by rw [finite_prime_condition_of_max_valuation_diff]; exact Real.rpow_pos_of_pos hxpos _
  have h_loc_3156 : exists_scaled_theta_polynomials C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [spe_100, ← Real.rpow_mul hx0]
  have h_loc_2460 : exists_scaled_theta_polynomials C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [spe_100, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have h_loc_2807 : logarithmic_error_1 C A₁ a x ^ C = w ^ 30 := by
    rw [finite_prime_condition_of_max_valuation_diff, ← Real.rpow_mul hx0, h_arg_482, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [h_arg_4937]
    push_cast
    ring
  have h3C : exists_scaled_theta_polynomials C A₁ a x ^ C ≤ w := by
    rw [h_loc_3156, h_arg_482]
    exact Real.rpow_le_rpow_of_exponent_le hx1 det_eq_weight_two_minor
  have h_le_315 : 0 ≤ exists_scaled_theta_polynomials C A₁ a x ^ C := Real.rpow_nonneg h_lt_723.le _
  have form_nonneg_of_mem : (degree_sum_le_cubic_bound a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ logarithmic_weight_2 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : logarithmic_weight_2 a x ^ 25 ≤ w := by
      rw [e1, h_arg_482]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [degree_sum_le_cubic_bound]
    linarith
  have h_le_4696 : (exists_integral_lift_of_integer A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [h_arg_13349, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [exists_integral_lift_of_integer]
    rw [e] at hc ⊢
    linarith
  have hn1 : (pow_le_pow_of_exponent_bound C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ exists_scaled_theta_polynomials C A₁ a x ^ (25 * C) := Real.rpow_nonneg h_lt_723.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : exists_scaled_theta_polynomials C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [h_loc_2460, h_arg_482, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have h_le_7134 : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [pow_le_pow_of_exponent_bound]
    linarith
  have h_loc_6540 : (0 : ℝ) ≤ pow_le_pow_of_exponent_bound C A₁ a x := Nat.cast_nonneg _
  have hn2 : (power_growth_estimate_of_le_pow C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C := by
      have := Real.rpow_nonneg h_loc_8819.le C
      positivity
    have hB : 10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 h_loc_6540 hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [h_loc_2807]
      linarith
    have hsq : (10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (exists_scaled_theta_polynomials C A₁ a x ^ C * pow_le_pow_of_exponent_bound C A₁ a x) + logarithmic_error_1 C A₁ a x ^ C))
    have h_loc_945 : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [power_growth_estimate_of_le_pow]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < degree_sum_le_cubic_bound a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < exists_integral_lift_of_integer A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < pow_le_pow_of_exponent_bound C A₁ a x := hpos _ (Real.rpow_pos_of_pos h_lt_723 _)
    have projection_eq_of_bracket_eq_zero : 0 < power_growth_estimate_of_le_pow C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos h_loc_8819 C
      have := Real.rpow_nonneg h_lt_723.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) projection_eq_of_bracket_eq_zero
  · have component_mul_projection_apply : x ^ relation_witness_weight C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : relation_witness_weight C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [relation_witness_weight, ← h_arg_11181, ← h_arg_5142]
        rw [h_arg_4937]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have h_loc_20314 : (0 : ℝ) ≤ degree_sum_le_cubic_bound a x := Nat.cast_nonneg _
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ exists_integral_lift_of_integer A₁ x := Nat.cast_nonneg _
    have h_ne_zero_639 : (0 : ℝ) ≤ power_growth_estimate_of_le_pow C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (degree_sum_le_cubic_bound a x : ℝ) * exists_integral_lift_of_integer A₁ x * pow_le_pow_of_exponent_bound C A₁ a x * power_growth_estimate_of_le_pow C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 h_ne_zero_639 (by positivity)
          apply mul_le_mul _ hn1 h_loc_6540 (by positivity)
          exact mul_le_mul form_nonneg_of_mem h_le_4696 matrix_comparison_of_local_data (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) height_cons_one_le_sum
      _ = x ^ relation_witness_weight C A₁ a := by rw [component_mul_projection_apply]; ring

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
