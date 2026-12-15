module
public import P.MatrixMeasureMulLe_M98563

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1

private theorem small_parameter_power_bound {c bounded_weighted_family_estimate : ℕ} {Θ T h Y η x p : ℝ} {n M : ℕ}
    (hx : 100 ≤ x) (h1 : x ≤ Θ) (hP : Θ ≤ x ^ p) (h_loc_8932 : p * c ≤ bounded_weighted_family_estimate) (hT : x ^ bounded_weighted_family_estimate ≤ T)
    (hM : (M : ℝ) ≤ Θ) (hη : η⁻¹ ≤ Θ) (hlt_103 : 0 < η) (h_loc_23530 : η ≤ x ^ (-(4 : ℝ)))
    (h_loc_24771 : n * Real.log Y ≤ Θ) (h_loc_16353 : Real.log (h * T) ≤ Θ) (hn : 2 ≤ n) :
    LogarithmicScaleBounds_1 c Θ T h Y η n M := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨by linarith, ?_, hM, hη, h_loc_24771, h_loc_16353, hlt_103, ?_, hn⟩
  · calc Θ ^ c ≤ (x ^ p) ^ c := pow_le_pow_left₀ (by linarith) hP c
      _ = x ^ (p * c) := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
      _ ≤ x ^ (bounded_weighted_family_estimate : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h_loc_8932
      _ = x ^ bounded_weighted_family_estimate := Real.rpow_natCast x bounded_weighted_family_estimate
      _ ≤ T := hT
  · have h4 : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
      rw [Real.rpow_neg hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h_le_4468 : (100 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
    rw [h4] at h_loc_23530
    calc η ≤ (x ^ 4)⁻¹ := h_loc_23530
      _ ≤ ((100 : ℝ) ^ 4)⁻¹ := inv_anti₀ (by norm_num) h_le_4468
      _ ≤ 1 / 10000 := by norm_num

set_option maxHeartbeats 400000 in
theorem exists_log_scale_chain_threshold : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ h_arg_4870 : ℕ, ∀ bounded_weighted_family_estimate : ℕ, h_arg_4870 ≤ bounded_weighted_family_estimate → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogarithmicScaleHypotheses C cp ϑ A₁ a x η n m L side →
    ∀ (ChainMatrixConditions A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 : ℝ),
    ChainParameterIdentities C cp A₁ a x η n m side ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 →
    ∀ (T h Y E ρ o ε U δ : ℝ), PowerScaleSeparation bounded_weighted_family_estimate B x a n T h Y E ρ o ε U δ →
      (LogarithmicScaleBounds_1 c h_arg_10458 T h Y η n (L * (m + 1))) ∧
      (LogarithmicScaleBounds_1 c h_arg_14000 T h Y η n (L * (r + 1) * N₀ * κ)) ∧
      (LogarithmicScaleBounds_1 c h_arg_2544 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))) ∧
      (LogarithmicScaleBounds_1 c h_arg_11184 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈relation_witness_weight C A₁ a * c⌉₊ + 1, fun bounded_weighted_family_estimate h_loc_8932 B => ?_⟩
  by_cases theta_pos_1 : 0 < ϑ
  swap
  · exact ⟨0, fun x _ η n m L side h0 => absurd h0.theta_pos_2 theta_pos_1⟩
  obtain ⟨x₁, hx₁⟩ := eventually_log_scale_bound C cp ϑ A₁ a
  obtain ⟨x₂, hx₂⟩ := eventually_log_power_bounds (|B| + 2) ϑ theta_pos_1
  refine ⟨max (max x₁ x₂) 100, ?_⟩
  intro x hx η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw T h Y E ρ o ε U δ hW
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_loc_2944 : 100 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have h_loc_3325 : 1 ≤ x := by linarith
  obtain ⟨f1, h_loc_22368, h_loc_22253, h_arg_13963, h_arg_11730, -, -, -, -, -, -, -, h_arg_875, -, h_arg_8717, fr, -, -, -, -⟩ :=
    hx₁ x hx1 η n m L side h0 ChainMatrixConditions A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_arg_10458 h_arg_14000 h_arg_2544 h_arg_11184 hw
  obtain ⟨height_succ_le_pow_two, h_loc_24946, h_arg_586⟩ := hx₂ x hx2
  have h_le_6252 : relation_witness_weight C A₁ a * c ≤ bounded_weighted_family_estimate := by
    have h1 : relation_witness_weight C A₁ a * c ≤ (⌈relation_witness_weight C A₁ a * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈relation_witness_weight C A₁ a * c⌉₊ : ℝ) ≤ bounded_weighted_family_estimate := by exact_mod_cast le_trans (Nat.le_succ _) h_loc_8932
    linarith
  have h_loc_7052 : (1 : ℝ) ≤ bounded_weighted_family_estimate := by exact_mod_cast le_trans (Nat.le_add_left 1 _) h_loc_8932
  have exc_100 : 2 ≤ Real.log x := by linarith [abs_nonneg B]
  have hlo_200 : 0 ≤ Real.log x := by linarith
  have hp1 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow h_loc_3325 (by norm_num)
  have h_loc_12444 : Real.log x ≤ Real.log x ^ 3 := by
    nlinarith [mul_nonneg hlo_200 (by nlinarith : (0 : ℝ) ≤ Real.log x ^ 2 - 1)]
  have h_loc_5694 : |B| * Real.log x ≤ (|B| + 2) * Real.log x ^ 3 := by
    calc |B| * Real.log x ≤ |B| * Real.log x ^ 3 := mul_le_mul_of_nonneg_left h_loc_12444 (abs_nonneg B)
      _ ≤ (|B| + 2) * Real.log x ^ 3 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Real.log x) 3]
  have h_loc_23678 : x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x := by
    calc x ^ (0.95 : ℝ) * (|B| * Real.log x) ≤ x ^ (0.95 : ℝ) * ((|B| + 2) * Real.log x ^ 3) :=
          mul_le_mul_of_nonneg_left h_loc_5694 (by linarith)
      _ = (|B| + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by ring
      _ ≤ x := h_arg_586
  have h_loc_11024 : |B| * Real.log x ≤ x :=
    le_trans (le_mul_of_one_le_left (mul_nonneg (abs_nonneg B) hlo_200) hp1) h_loc_23678
  have h_loc_20404 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hlo_200
  have h_loc_24771 : (n : ℝ) * Real.log Y ≤ x := by
    have h_le_2571 : 0 ≤ Real.log Y := Real.log_nonneg hW.height_mul_time_le
    have h_loc_2689 : Real.log Y ≤ |B| * Real.log x := le_trans hW.log_scale_le_3 h_loc_20404
    exact le_trans (mul_le_mul h0.scale_error_le_fourth_pow h_loc_2689 h_le_2571 (Real.rpow_nonneg hx0 _)) h_loc_23678
  have h_loc_16353 : Real.log (h * T) ≤ x := by
    rcases le_or_gt (Real.log (h * T)) 0 with hneg | hpos
    · linarith
    · have h1 : Real.log (h * T) ≤ bounded_weighted_family_estimate * Real.log (h * T) := le_mul_of_one_le_left hpos.le h_loc_7052
      linarith [hW.weighted_log_le]
  have h_ne_zero_950 : 0 < x ^ (-a) := Real.rpow_pos_of_pos (by linarith) _
  have hlt_103 : 0 < η := lt_of_lt_of_le h_ne_zero_950 h0.log_bound_6
  have h_le_1717 : η⁻¹ ≤ x ^ a := by
    have := inv_anti₀ h_ne_zero_950 h0.log_bound_6
    rwa [Real.rpow_neg hx0, inv_inv] at this
  have hn2 : 2 ≤ n := by
    have abv_100 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ (by linarith)
    have h7 : 2 ≤ (|B| + 2) * Real.log x ^ 6 := by nlinarith [abs_nonneg B]
    have : (2 : ℝ) ≤ n := by linarith [h0.measure_eq_of_bound]
    exact_mod_cast this
  have hr : (r : ℝ) + 1 ≤ x := by
    have : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
    linarith
  have hm : (m : ℝ) + 1 ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.nat_abs_le_level_bound
    linarith
  have harnack_imaginary_part : a + 1 ≤ determinant_equations_of_local_bounds a := by unfold determinant_equations_of_local_bounds; linarith [le_max_left a 4]
  have h_loc_15258 : 6 ≤ determinant_equations_of_local_bounds a := by unfold determinant_equations_of_local_bounds; linarith [le_max_right a 4]
  have h_le_5806 : h_arg_10458 = x ^ determinant_equations_of_local_bounds a := by rw [hw.log_value_eq]; rfl
  have h_le_1350 : h_arg_14000 = h_arg_10458 ^ transfer_of_algebraic_independent_images C A₁ := by rw [hw.log_parameter_eq, hw.log_value_eq]; rfl
  have h_loc_3391 : h_arg_2544 = h_arg_14000 ^ transfer_of_algebraic_independent_images C A₁ := by rw [hw.log_scale_eq, hw.log_parameter_eq]; rfl
  have hK : 2 * ⌈A₁⌉₊ + 28 ≤ transfer_of_algebraic_independent_images C A₁ := by unfold transfer_of_algebraic_independent_images; omega
  have hK2 : 2 ≤ transfer_of_algebraic_independent_images C A₁ := by unfold transfer_of_algebraic_independent_images; omega
  have h_le_3554 : 100 ≤ h_arg_10458 := by linarith
  have h_le_1820 : 0 ≤ h_arg_10458 := by linarith
  have h_le_2232 : x ^ a ≤ h_arg_10458 := by
    rw [h_le_5806]; exact Real.rpow_le_rpow_of_exponent_le h_loc_3325 (by linarith)
  have h_le_1934 : x ^ a * x ≤ h_arg_10458 := by
    rw [h_le_5806, ← Real.rpow_add_one (by linarith : x ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le h_loc_3325 harnack_imaginary_part
  have lie_103 : (N₀ : ℝ) ≤ h_arg_10458 ^ 26 := by
    have hN : N₀ = ⌈h_arg_10458 ^ 25⌉₊ := by rw [hw.modulus_eq_prod, hw.log_value_eq]; rfl
    have hlt := Nat.ceil_lt_add_one (pow_nonneg h_le_1820 25)
    have hp : 1 ≤ h_arg_10458 ^ 25 := one_le_pow₀ (by linarith)
    have h_loc_18083 := mul_le_mul_of_nonneg_left h_le_3554 (by linarith : (0 : ℝ) ≤ h_arg_10458 ^ 25)
    have h_loc_12469 : h_arg_10458 ^ 26 = h_arg_10458 ^ 25 * h_arg_10458 := pow_succ h_arg_10458 25
    rw [hN]
    linarith
  have hκ : (κ : ℝ) ≤ h_arg_10458 ^ (2 * ⌈A₁⌉₊ + 1) := by
    have hk : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊ := by rw [hw.kappa_eq_ceil_inv_sq]; rfl
    have hinv : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hx0, inv_inv]
    have h_ne_zero_861 : (0 : ℝ) ≤ ⌈A₁⌉₊ := Nat.cast_nonneg _
    have h_loc_13737 : A₁ ≤ ⌈A₁⌉₊ := Nat.le_ceil A₁
    have hy1 : 1 ≤ x ^ A₁ := Real.one_le_rpow h_loc_3325 (by linarith [h0.twenty_le_scale])
    have hy : x ^ A₁ ≤ h_arg_10458 ^ ⌈A₁⌉₊ := by
      calc x ^ A₁ ≤ x ^ (determinant_equations_of_local_bounds a * ⌈A₁⌉₊) :=
            Real.rpow_le_rpow_of_exponent_le h_loc_3325
              (by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ determinant_equations_of_local_bounds a - 1) h_ne_zero_861,
                (by ring : determinant_equations_of_local_bounds a * ⌈A₁⌉₊ = (determinant_equations_of_local_bounds a - 1) * ⌈A₁⌉₊ + ⌈A₁⌉₊)])
        _ = (x ^ determinant_equations_of_local_bounds a) ^ ⌈A₁⌉₊ := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
        _ = h_arg_10458 ^ ⌈A₁⌉₊ := by rw [h_le_5806]
    have hy2 : (x ^ A₁) ^ 2 ≤ (h_arg_10458 ^ ⌈A₁⌉₊) ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
    have hlt := Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.2 (Real.rpow_nonneg hx0 (-A₁))) 2)
    rw [← hk, hinv] at hlt
    have hP0 : 0 ≤ (h_arg_10458 ^ ⌈A₁⌉₊) ^ 2 := by positivity
    have h_loc_18083 := mul_le_mul_of_nonneg_left h_le_3554 hP0
    have h_le_4318 : 1 ≤ (x ^ A₁) ^ 2 := one_le_pow₀ hy1
    have e : h_arg_10458 ^ (2 * ⌈A₁⌉₊ + 1) = (h_arg_10458 ^ ⌈A₁⌉₊) ^ 2 * h_arg_10458 := by
      rw [pow_succ, mul_comm 2 ⌈A₁⌉₊, pow_mul]
    linarith
  have hLr : (L : ℝ) * (r + 1) ≤ h_arg_10458 :=
    le_trans (mul_le_mul h0.matrix_card_le hr (by positivity) (Real.rpow_nonneg hx0 _)) h_le_1934
  have hM2 : (L : ℝ) * (r + 1) * N₀ * κ ≤ h_arg_14000 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ ≤ h_arg_10458 * h_arg_10458 ^ 26 * h_arg_10458 ^ (2 * ⌈A₁⌉₊ + 1) :=
          mul_le_mul (mul_le_mul hLr lie_103 (by positivity) h_le_1820) hκ (by positivity)
            (mul_nonneg h_le_1820 (pow_nonneg h_le_1820 _))
      _ = h_arg_10458 ^ (2 * ⌈A₁⌉₊ + 28) := by ring
      _ ≤ h_arg_10458 ^ transfer_of_algebraic_independent_images C A₁ := pow_le_pow_right₀ (by linarith) hK
      _ = h_arg_14000 := h_le_1350.symm
  have h_le_6772 : 1 ≤ h_arg_14000 := by linarith
  have hM3 : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_arg_2544 := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ h_arg_14000 * h_arg_14000 :=
          mul_le_mul hM2 (hr.trans (f1.trans h_loc_22368)) (by positivity) (by linarith)
      _ = h_arg_14000 ^ 2 := by ring
      _ ≤ h_arg_14000 ^ transfer_of_algebraic_independent_images C A₁ := pow_le_pow_right₀ h_le_6772 hK2
      _ = h_arg_2544 := h_loc_3391.symm
  have hP : h_arg_11184 ≤ x ^ relation_witness_weight C A₁ a := h_arg_11730
  have h_le_2539 : η⁻¹ ≤ h_arg_10458 := h_le_1717.trans h_le_2232
  have h_mem_288 : x ≤ h_arg_14000 := f1.trans h_loc_22368
  have hx3 : x ≤ h_arg_2544 := h_mem_288.trans h_loc_22253
  have h_le_4468 : x ≤ h_arg_11184 := hx3.trans h_arg_13963
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine small_parameter_power_bound h_loc_2944 f1 (h_loc_22368.trans (h_loc_22253.trans (h_arg_13963.trans hP))) h_le_6252 hW.hundred_le_thirtieth_power ?_ h_le_2539 hlt_103
      h0.scale_eq_4 (h_loc_24771.trans f1) (h_loc_16353.trans f1) hn2
    push_cast
    exact le_trans (mul_le_mul h0.matrix_card_le hm (by positivity) (Real.rpow_nonneg hx0 _)) h_le_1934
  · exact small_parameter_power_bound h_loc_2944 h_mem_288 (h_loc_22253.trans (h_arg_13963.trans hP)) h_le_6252 hW.hundred_le_thirtieth_power (by exact_mod_cast hM2)
      (h_le_2539.trans h_loc_22368) hlt_103 h0.scale_eq_4 (h_loc_24771.trans h_mem_288) (h_loc_16353.trans h_mem_288) hn2
  · exact small_parameter_power_bound h_loc_2944 hx3 (h_arg_13963.trans hP) h_le_6252 hW.hundred_le_thirtieth_power (by exact_mod_cast hM3)
      (h_le_2539.trans (h_loc_22368.trans h_loc_22253)) hlt_103 h0.scale_eq_4 (h_loc_24771.trans hx3) (h_loc_16353.trans hx3) hn2
  · exact small_parameter_power_bound h_loc_2944 h_le_4468 hP h_le_6252 hW.hundred_le_thirtieth_power h_arg_875
      (h_le_2539.trans (h_loc_22368.trans (h_loc_22253.trans h_arg_13963))) hlt_103 h0.scale_eq_4 (h_loc_24771.trans h_le_4468) (h_loc_16353.trans h_le_4468) hn2

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights.LogarithmicEstimates_1
