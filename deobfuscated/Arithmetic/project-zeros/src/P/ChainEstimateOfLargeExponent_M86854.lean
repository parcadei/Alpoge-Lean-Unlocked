module
public import P.PowerGrowthEstimateOfLePow_M84578
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

set_option maxHeartbeats 800000 in
theorem chain_estimate_of_large_exponent : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)) ∧
      ((N'' : ℝ) ≤ T) ∧
      (((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4) ∧
      (h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T) ∧
      (C * N' * (100 + h_arg_2544 ^ C) ≤ T ^ (1 / 100 : ℝ)) ∧
      (N'' * (10 * (C * N' * (100 + h_arg_2544 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)) ∧
      (10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))) := by
  intro C cp ϑ A₁ a _
  obtain ⟨x₀, hx₀⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  refine ⟨⌈(20000 : ℝ) * relation_witness_weight C A₁ a⌉₊, fun bounded_weighted_family_estimate h_loc_8932 B => ⟨max x₀ 100, fun x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N''
    eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw T h Y E ρ o ε U δ hW => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h_loc_15795, h_le_5220, -, h_loc_11316, -, hN', h_loc_21775, hM, h_le_8100, hn1, -, -, h_loc_16964, h_loc_16694, h_arg_5553⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
  obtain ⟨P, hP⟩ : ∃ P, x ^ relation_witness_weight C A₁ a = P := ⟨_, rfl⟩
  rw [hP] at h5 h_loc_21775
  have h_loc_2944 : (100 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := h0.one_le_x
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hxP : x ≤ P := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have h_le_3849 : (100 : ℝ) ≤ P := h_loc_2944.trans hxP
  have hP0 : (0 : ℝ) ≤ P := by linarith
  have h_loc_6280 : ∀ k : ℕ, 1 ≤ k → (100 : ℝ) ≤ P ^ k := fun k hk =>
    h_le_3849.trans (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) hk)
  have pol_110 : (1 : ℝ) ≤ T := (one_le_pow₀ hx1).trans hW.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hW.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  have h_le_7061 : P ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have hk : 10 * relation_witness_weight C A₁ a ≤ (bounded_weighted_family_estimate : ℝ) * (1 / 2000) := by
      have hc1 : (20000 : ℝ) * relation_witness_weight C A₁ a ≤ bounded_weighted_family_estimate :=
        (Nat.le_ceil _).trans (by exact_mod_cast h_loc_8932)
      linarith
    have ten_101 := rpow_le_of_exponent_bound hW.hundred_le_thirtieth_power hx1 (by norm_num : (0 : ℝ) < 1 / 2000) hk
    rw [← hP, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
    convert ten_101 using 2
    push_cast
    ring
  have h_loc_22210 : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have polynomial_relation_iff : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hT : T ^ (1 / 2000 : ℝ) ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num : (1 / 2000 : ℝ) ≤ 1)
  have h_loc_18133 : P ≤ P ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ P) (by norm_num : 1 ≤ 10)
  have h_le_3497 : P ^ 10 ≤ T := h_le_7061.trans hT
  have hle_124 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_12726 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_loc_8646 : (n : ℝ) ≤ x := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.nat_abs_le_level_bound
  have hm : (m : ℝ) ≤ x := hmn.trans h_loc_8646
  have hm1 : (m : ℝ) + 1 ≤ x := by linarith
  have h_le_4278 : 0 ≤ (side : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) hle_124.le
  have exists_bounded_automorphy_factor_1 : (side : ℝ) * Real.log 2 ≤ x := (mul_le_of_le_one_right (Nat.cast_nonneg _) h_loc_12726).trans h_le_8100
  have analytic_geometry : (0 : ℝ) ≤ C := by linarith [h0.one_le_constant]
  have h_le_822 : C ≤ P := h_loc_16694.trans hxP
  have h_loc_18092 : (N' : ℝ) ≤ P := hN'.trans h5
  have h_loc_6540 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 h0.theta_pos_2.le).trans h0.measure_eq_of_bound
  have hE : E ≤ x ^ 3 := hW.error_le_of_box_approximation.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_8646 3)
  have h_le_3124 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_5300 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : x * x = x ^ 2 := by ring
  have h_loc_16361 : ∀ k : ℕ, x ^ k ≤ P ^ k := fun k => pow_le_pow_left₀ hx0 hxP k
  have h_loc_9582 : 8 * P ^ 5 ≤ P ^ 10 := by
    have h_le_825 := h_loc_6280 5 (by norm_num)
    calc 8 * P ^ 5 ≤ P ^ 5 * P ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = P ^ 10 := by ring
  have hA : (N₀ : ℝ) * κ * L * (r + 1) ≤ P := by
    have hAn : N₀ * κ * L * (r + 1) ≤ L * (r + 1) * N₀ * κ * N' * (r + 1) := by
      have e : L * (r + 1) * N₀ * κ * N' * (r + 1) = N₀ * κ * L * (r + 1) * (N' * (r + 1)) := by ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc := ((Nat.cast_le (α := ℝ)).mpr hAn).trans hM
    push_cast at hc
    exact hc.trans h5
  have h_ne_zero_861 : (0 : ℝ) ≤ (N₀ : ℝ) * κ * L * (r + 1) := by positivity
  have hA' : (N₀ : ℝ) * κ * L ≤ P :=
    (le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])).trans hA
  have h_le_1955 : C * (N' : ℝ) ≤ P * P := mul_le_mul h_le_822 h_loc_18092 (Nat.cast_nonneg _) hP0
  have h_le_7599 : 0 ≤ h_arg_2544 := by linarith
  have h_le_8768 : 0 ≤ h_arg_2544 ^ C := Real.rpow_nonneg h_le_7599 C
  have h_loc_18083 : 100 + h_arg_2544 ^ C ≤ P + P := add_le_add h_le_3849 (h_le_5220.trans h5)
  have abv_100 : C * N' * (100 + h_arg_2544 ^ C) ≤ 2 * P ^ 3 := by
    calc C * N' * (100 + h_arg_2544 ^ C) ≤ P * P * (P + P) :=
          mul_le_mul h_le_1955 h_loc_18083 (by linarith) (mul_nonneg hP0 hP0)
      _ = 2 * P ^ 3 := by ring
  have h_le_676 : 0 ≤ C * (N' : ℝ) * (100 + h_arg_2544 ^ C) :=
    mul_nonneg (mul_nonneg analytic_geometry (Nat.cast_nonneg _)) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h_loc_15795.trans (h3.trans (h4.trans h5))).trans (h_loc_18133.trans h_le_7061)
  · exact h_loc_18092.trans (h_loc_18133.trans h_le_7061)
  · exact h_loc_21775.trans (h_loc_18133.trans h_le_3497)
  · have hS : (m : ℝ) * (side * Real.log 2) + E ≤ 2 * x ^ 3 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm exists_bounded_automorphy_factor_1 h_le_4278 hx0
      linarith
    have h_loc_3640 : (0 : ℝ) ≤ 2 * x ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hx0 3)
    have combine_arithmetic_bounds : (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E) ≤ T / 4 := by
      calc (N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)
          ≤ (N₀ : ℝ) * κ * L * (m + 1) * (2 * x ^ 3) := mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ P * x * (2 * x ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hA' hm1 (by positivity) hP0) h_loc_3640
        _ ≤ P * P * (2 * P ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hxP hP0)
            (mul_le_mul_of_nonneg_left (h_loc_16361 3) (by norm_num)) h_loc_3640 (mul_nonneg hP0 hP0)
        _ = 2 * P ^ 5 := by ring
        _ ≤ T / 4 := by linarith
    calc _ = h * ((N₀ : ℝ) * κ * L * (m + 1) * ((m : ℝ) * (side * Real.log 2) + E)) := by push_cast; ring
      _ ≤ h * (T / 4) := mul_le_mul_of_nonneg_left combine_arithmetic_bounds log_height_linear_family
      _ = h * T / 4 := by ring
  · have h_loc_7038 : ε * n ≤ 1 := by
      have hε := hW.epsilon_le_one_div_hundred
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two] at hε
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
      calc ε * n ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hW.epsilon_nonneg
        _ ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hε hn2.le
        _ = 1 := inv_mul_cancel₀ hn2.ne'
    have tan_101 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hW.epsilon_nonneg (Nat.cast_nonneg _)) (sq_nonneg _)
    have hq : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := by
      have det_eq_weight_two_minor : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h_le_4278 exists_bounded_automorphy_factor_1 2
      calc ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ 1 * x ^ 2 :=
            mul_le_mul h_loc_7038 det_eq_weight_two_minor (sq_nonneg _) (by norm_num)
        _ = x ^ 2 := one_mul _
    have h_loc_12538 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_8646 2
    have h_le_1967 : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      linarith [hW.error_nonneg, sq_nonneg (n : ℝ)]
    have hWs : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by
      have : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx1
      linarith
    have hX : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
      have hc : C * (((m : ℝ) + 1) / (r + 1)) ≤ x := by
        calc C * (((m : ℝ) + 1) / (r + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left h_loc_16964 analytic_geometry
          _ = 4 * C / cp := by ring
          _ ≤ x := h_arg_5553
      unfold X₁
      refine (mul_le_mul_of_nonneg_right hc h_le_1967).trans ?_
      calc x * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) ≤ x * (4 * x ^ 3) :=
            mul_le_mul_of_nonneg_left hWs hx0
        _ = 4 * x ^ 4 := by ring
    have hB : (m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε ≤ 5 * x ^ 4 := by
      have : (m : ℝ) * (side * Real.log 2) ≤ x * x := mul_le_mul hm exists_bounded_automorphy_factor_1 h_le_4278 hx0
      linarith
    have h_loc_12322 : (N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε) ≤ T := by
      have s1 := mul_le_mul_of_nonneg_left hB h_ne_zero_861
      have s2 : (N₀ : ℝ) * κ * L * (r + 1) * (5 * x ^ 4) ≤ P * (5 * P ^ 4) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left (h_loc_16361 4) (by norm_num)) (by positivity) hP0
      have mul_vec_eq_zero_of_det_ne_zero : P * (5 * P ^ 4) ≤ T := by
        have e : P * (5 * P ^ 4) = 5 * P ^ 5 := by ring
        rw [e]
        linarith [h_loc_6280 5 (by norm_num)]
      exact s1.trans (s2.trans mul_vec_eq_zero_of_det_ne_zero)
    calc _ = h * ((N₀ : ℝ) * κ * L * (r + 1) * ((m : ℝ) * (side * Real.log 2) + X₁ C n m r side E ε)) := by
          ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left h_loc_12322 log_height_linear_family
  · have h_le_2847 : 2 * P ^ 3 ≤ P ^ 10 := by
      calc 2 * P ^ 3 ≤ P ^ 7 * P ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith [h_loc_6280 7 (by norm_num)]) (pow_nonneg hP0 3)
        _ = P ^ 10 := by ring
    exact abv_100.trans (h_le_2847.trans (h_le_7061.trans h_loc_22210))
  · have h_loc_4302 : (300 : ℝ) ≤ P ^ 3 := by
      have h_loc_24669 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_3849 3
      norm_num at h_loc_24669
      linarith
    have combine_arithmetic_bounds : 10 * (C * N' * (100 + h_arg_2544 ^ C)) + 300 ≤ 21 * P ^ 3 := by linarith
    have h7 : (N'' : ℝ) * (10 * (C * N' * (100 + h_arg_2544 ^ C)) + 300) ≤ P ^ 10 := by
      calc (N'' : ℝ) * (10 * (C * N' * (100 + h_arg_2544 ^ C)) + 300) ≤ P * (21 * P ^ 3) :=
            mul_le_mul h_loc_21775 combine_arithmetic_bounds (by linarith) hP0
        _ = 21 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_loc_6280 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
    exact h7.trans (h_le_7061.trans h_loc_22210)
  · have hnum : 10 * (N'' : ℝ) * C * N' * C ≤ T ^ (1 / 2 : ℝ) := by
      have e1 : (N'' : ℝ) * (C * N') ≤ P * (P * P) :=
        mul_le_mul h_loc_21775 h_le_1955 (mul_nonneg analytic_geometry (Nat.cast_nonneg _)) hP0
      have e2 : (N'' : ℝ) * (C * N') * C ≤ P * (P * P) * P :=
        mul_le_mul e1 h_le_822 analytic_geometry (mul_nonneg hP0 (mul_nonneg hP0 hP0))
      calc 10 * (N'' : ℝ) * C * N' * C = 10 * ((N'' : ℝ) * (C * N') * C) := by ring
        _ ≤ 10 * (P * (P * P) * P) := by linarith
        _ = 10 * P ^ 4 := by ring
        _ ≤ P ^ 6 * P ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith [h_loc_6280 6 (by norm_num)]) (pow_nonneg hP0 4)
        _ = P ^ 10 := by ring
        _ ≤ T ^ (1 / 2 : ℝ) := h_le_7061.trans polynomial_relation_iff
    have h_loc_17865 : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) / T := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num, Real.rpow_sub adj_101, Real.rpow_one]
    rw [h_loc_17865]
    calc 10 * (N'' : ℝ) * (C * N' * (C / T)) = (10 * (N'' : ℝ) * C * N' * C) / T := by ring
      _ ≤ T ^ (1 / 2 : ℝ) / T := div_le_div_of_nonneg_right hnum adj_101.le

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
