module
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

private theorem small_power_error_bound {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (has_matrix_derivative_at_ratio : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have h_loc_18716 : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK analytic_polynomial_condition_of_special_linear
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have h_loc_20274 : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have h_loc_10927 : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have h_le_6009 : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have eval_zero_combination_eq_sq : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have h_loc_3240 := mul_le_mul_of_nonneg_right (h_loc_18716 19 (by norm_num)) (hpos 120)
  have h_loc_18010 := mul_le_mul_of_nonneg_right (h_loc_18716 18 (by norm_num)) (hpos 120)
  have h_loc_4490 := mul_le_mul_of_nonneg_right (h_loc_18716 17 (by norm_num)) (hpos 120)
  have dominates_ackermann_of_graded_generators := mul_le_mul_of_nonneg_right (h_loc_18716 6 (by norm_num)) (hpos 130)
  have h_loc_17752 := hpos 120
  have h_loc_12980 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_loc_20274] at hK; linarith
  · rw [h_loc_10927] at hU; linarith
  · rw [h_le_6009] at hS; linarith
  · rw [eval_zero_combination_eq_sq] at hF; linarith

theorem exists_chain_matrix_threshold : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (log_scale_bound N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (logarithmic_error_bound C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (log_growth_bound_2 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (log_growth_bound_2 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * relation_witness_weight C A₁ a⌉₊ + 600, ?_⟩
  intro bounded_weighted_family_estimate h_loc_8932 B
  obtain ⟨x₁, hx₁⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, neg_three_quarters_lt_im, h_mem_2555, h_arg_12530, -, -, -, -, hN', h_loc_21775, -, -, hnx, h_le_4404, -, -, h_loc_16694, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
  have h_loc_2944 : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have h_loc_17159 : (600 : ℝ) ≤ bounded_weighted_family_estimate := by exact_mod_cast (show 600 ≤ bounded_weighted_family_estimate by omega)
  have h_loc_6647 : 100 * relation_witness_weight C A₁ a ≤ bounded_weighted_family_estimate :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * relation_witness_weight C A₁ a⌉₊ ≤ bounded_weighted_family_estimate by omega))
  have hT := hW.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have adj_101 : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have h_lt_348 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ relation_witness_weight C A₁ a ≤ s ^ 2 := by
    have h1 := rpow_le_of_exponent_bound (s := 1 / 100) hT hx1 (by norm_num) (show relation_witness_weight C A₁ a ≤ bounded_weighted_family_estimate * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := rpow_le_of_exponent_bound (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := rpow_le_of_exponent_bound (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ h_lt_348.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 h_lt_348.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v wed_100 =>
    (Real.sqrt_le_sqrt wed_100).trans_eq (Real.sqrt_sq h_lt_348.le)
  have h_loc_21079 : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at h_arg_12530; linarith
  have h_loc_19457 : (N' : ℝ) ≤ s ^ 2 := by linarith
  have h_loc_11822 : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_le_4404
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have integral_finset := h0.one_le_constant
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul h_loc_16694 (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have commuting_span_involution_bound : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul adj_101,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg adj_101]
  have eval_zero_combination_eq_sq := commuting_span_involution_bound 120 (6 / 10) (by norm_num)
  have h_loc_14860 := commuting_span_involution_bound 140 (7 / 10) (by norm_num)
  have field_condition_of_matrix_valuation := commuting_span_involution_bound 180 (9 / 10) (by norm_num)
  have h_loc_12645 := commuting_span_involution_bound 130 (13 / 20) (by norm_num)
  have ho := hW.valuation_le_one_of_integral_model
  rw [h_loc_14860] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [log_growth_bound_2, logarithmic_error_bound, log_scale_bound]
  rw [eval_zero_combination_eq_sq, field_condition_of_matrix_valuation, h_loc_12645]
  exact small_power_error_bound (inv_pos.2 h_lt_348) hy (Real.sqrt_nonneg _) (key _ (hsq _ h_loc_21079))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ h_loc_19457))
    (Real.sqrt_nonneg _) (key _ (hsq _ h_loc_11822)) ho

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
