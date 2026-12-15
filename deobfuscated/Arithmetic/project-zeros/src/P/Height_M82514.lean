module

public import P.ScaleErrorLeFourthPow_M42569

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base

variable {T h Y h_arg_11094 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_arg_11094 Θ η s c K n)
include b

theorem height_1 {a ρ rr ν o h_arg_120 M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (h_le_5827 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (h_loc_5653 : 0 ≤ ν) (h_loc_14183 : ν ^ 2 ≤ M * h_arg_120) (h_le_1001 : 0 ≤ o) (h_le_1058 : o ≤ 1)
    (h_lt_1281 : 0 ≤ rr) (h_loc_5812 : rr ≤ h_arg_11094) (h_le_4681 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (h_arg_14022 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_arg_120 + 1) := by
  have hT := b.hundred_le_thirtieth_power
  have h_le_3732 := b.one_le_height_2
  have hΘ := b.hundred_le_theta
  have h_loc_14572 := b.index_le_theta
  have hK1 := b.one_le_parameter_1
  have hK0 : 0 ≤ K := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have adj_101 : 0 ≤ T := by linarith
  have h_le_1863 : 0 ≤ |C₁| := abs_nonneg _
  have h_loc_16208 : 0 ≤ h_arg_120 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have h_le_7870 : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (h_arg_120 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_7870 h_le_5827) (by linarith)
  have h_loc_5322 : h ≤ h * M' * ρ * (h_arg_120 + 1) := by
    have e : h * M' * ρ * (h_arg_120 + 1) = h * (M' * ρ * (h_arg_120 + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have h_loc_24386 : 0 ≤ h * M' * ρ * (h_arg_120 + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have h_loc_17390 : o ^ 2 ≤ 1 := by nlinarith
  have h_le_1405 : 0 ≤ M * h_arg_120 := mul_nonneg (by linarith) h_loc_16208
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (h_arg_120 + 1) := by nlinarith
  have h_le_8555 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (h_arg_120 + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (h_arg_120 + 1)) :=
          mul_le_mul_of_nonneg_left hS h_le_8555
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (h_arg_120 + 1)) := by ring
  have mem_base_of_mem_dvr_localizations : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (h_arg_120 + 1))) := by
    have h_ne_zero_368 : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg h_le_8555 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) h_ne_zero_368
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (h_arg_120 + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) h_le_1863
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (h_arg_120 + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have h_le_4227 : 0 ≤ Θ ^ 4 := pow_nonneg h_le_3767 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) h_le_4227) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right h_loc_14572 h_le_4227]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul h_loc_14572 s0 hpos h_le_3767
    have mul_vec_eq_zero_of_det_ne_zero : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have determinant_product_equations_of_pos : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_le_3767 7)
    have det_102 : 0 ≤ Θ ^ 7 := pow_nonneg h_le_3767 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have h_le_6268 : Θ ^ 8 ≤ h := ((b.theta_pow_le_scale_2 (by norm_num)).trans b.scale_le_threshold).trans b.scale_le_height
  have height_pair_one : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (h_arg_120 + 1) := by
    rcases h_le_4681 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact h_loc_24386
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left h_le_5827 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.scale_le_height]
    have h_lt_325 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.scale_product_pos_1.ne'] at l1
      have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.log_height_mul_scale_le_bound, b.theta_lower_bound, b.hundred_le]
    have h_loc_13804 : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have h_loc_21330 : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have h_mem_1528 : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg h_loc_21330 h_lt_325
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul h_loc_13804 hL h_lt_325 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg h_le_3767 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_mem_1528
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY h_mem_1528 hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (h_arg_120 + 1) := (hb2.trans h_le_6268).trans h_loc_5322
  have h_le_4248 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_3732 (one_le_pow₀ (by linarith)))
  have h_ne_zero_522 : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.scale_product_pos_1.ne' (by linarith)]
    linarith [b.log_height_mul_scale_le_bound, b.log_scale_le_bound, b.theta_lower_bound]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have rea_104 : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.theta_lower_bound, b.hundred_le]) 2
  have matrix_submodule_eq : 0 ≤ T ^ 6 := pow_nonneg adj_101 6
  have h_diff : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) matrix_submodule_eq) h_le_4248
  have int_109 : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right rea_104 matrix_submodule_eq) h_ne_zero_522 h_le_4248 (mul_nonneg (sq_nonneg _) matrix_submodule_eq)
  have h_mem_2364 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have h_loc_3391 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_3767 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_loc_14572 h_loc_3391
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have integral_polynomial_hypothesis_of_aux_conditions : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [integral_polynomial_hypothesis_of_aux_conditions]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg h_le_3767 h_loc_3391)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.theta_pow_le_scale_2 (by norm_num)
    have h_loc_9582 : 8 * K * Θ ^ 3 ≤ T := by linarith [b.scale_le_threshold]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right h_loc_9582 matrix_submodule_eq
      _ = T ^ 7 := by ring
  have h_le_1057 : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.scale_pow_le_2
  have height_affine_pair_le : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (h_arg_120 + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_diff
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ int_109 h_diff hK0
      _ ≤ h * M' * ρ * (h_arg_120 + 1) := (h_mem_2364.trans h_le_1057).trans h_loc_5322
  have projection_relations_vanish : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_arg_120 + 1) =
      9 * (|C₁| * (h * M' * ρ * (h_arg_120 + 1))) + |C₃| * (h * M' * ρ * (h_arg_120 + 1)) + 2 * (h * M' * ρ * (h_arg_120 + 1)) := by
    ring
  rw [projection_relations_vanish]
  have p1 := mul_nonneg h_le_1863 h_loc_24386
  have p2 := mul_nonneg (abs_nonneg C₃) h_loc_24386
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.RealLogarithm_3.Base
