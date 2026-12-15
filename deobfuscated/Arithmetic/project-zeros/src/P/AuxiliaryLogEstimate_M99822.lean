module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs

theorem auxiliary_log_estimate {h n r eA e' H M₀ N₃ W directional_polynomial_function_condition CompatibleLieCongruences E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (h_loc_3537 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (lie_bracket_eq_zero_of_ne : eA - n ≤ e') (h_arg_6000 : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (h_loc_7038 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ directional_polynomial_function_condition + r * M₀) (h_arg_10739 : r * eA ≤ H)
    (h_le_7311 : 0 ≤ directional_polynomial_function_condition) (hWr : directional_polynomial_function_condition ≤ r * (H * M₀)) (h_loc_18103 : CompatibleLieCongruences ≤ e' * directional_polynomial_function_condition)
    (hΘ : 100 ≤ Θ) (h_loc_10102 : D ≤ h * Θ) (h_arg_1496 : H ≤ Θ) (h_loc_20499 : M₀ ≤ Θ) (h_loc_2619 : N₃ ≤ Θ ^ 301) (h_loc_1916 : n ≤ Θ)
    (h_loc_16224 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * directional_polynomial_function_condition - CompatibleLieCongruences) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * CompatibleLieCongruences * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * directional_polynomial_function_condition - CompatibleLieCongruences) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have h_lt_325 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have coefficient_norm_4 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have h_ne_zero_173 : 0 ≤ H := by linarith
  have lie_103 : 0 ≤ N₃ := by linarith
  have first_period_eq : 0 ≤ M₀ := by linarith
  have log_height_linear_family : 0 ≤ h := by linarith
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h_mem_1801 : 0 ≤ eA := le_trans he0 h_arg_6000
  have h_loc_13571 : 0 ≤ H * M₀ := mul_nonneg h_ne_zero_173 first_period_eq
  have h_loc_425 : 0 ≤ h * L2 := mul_nonneg log_height_linear_family h_lt_325.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 h_lt_325.le) (mul_le_mul_of_nonneg_right h_arg_6000 h_lt_325.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε form_nonneg_of_mem)) h_loc_7038
  have analytic_geometry : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC log_height_linear_family) h_loc_13571) lie_103
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) analytic_geometry
  have a1 := mul_le_mul_of_nonneg_left hD h_ne_zero_173
  have evr_100 := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg log_height_linear_family h_mem_1801) h_lt_325.le)
  have c1 : directional_polynomial_function_condition * (eA - e') ≤ directional_polynomial_function_condition * n := mul_le_mul_of_nonneg_left (by linarith) h_le_7311
  have c2 : directional_polynomial_function_condition ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn h_loc_13571)
  have curve_point_vanishing_of_fiber_hypotheses : directional_polynomial_function_condition * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 form_nonneg_of_mem
  have integer_ring_criterion_of_saturation := mul_le_mul_of_nonneg_left (c1.trans curve_point_vanishing_of_fiber_hypotheses) h_loc_425
  have d1 := mul_le_mul_of_nonneg_left h_arg_10739 (mul_nonneg h_loc_425 first_period_eq)
  have h_loc_24386 : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg log_height_linear_family h_loc_13571) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right coefficient_norm_4.le h_loc_24386
  have e2 := mul_le_mul_of_nonneg_right (coefficient_norm_4.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg log_height_linear_family h_loc_13571)
  have h_loc_12930 : 1 ≤ M₀ * n ^ 2 := by nlinarith only [h_loc_3537, hn2]
  have spe_100 := mul_le_mul_of_nonneg_left h_loc_12930 (mul_nonneg h_ne_zero_173 log_height_linear_family)
  have hX : H * (D + h) - h * (e' * directional_polynomial_function_condition - CompatibleLieCongruences) * L2 - h * CompatibleLieCongruences * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, evr_100, integer_ring_criterion_of_saturation, d1, e1, e2, spe_100]
  have hX' := mul_le_mul_of_nonneg_left hX lie_103
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * directional_polynomial_function_condition - CompatibleLieCongruences) * L2 :=
    mul_nonneg (mul_nonneg log_height_linear_family (by linarith)) h_lt_325.le
  have h_le_6288 : h ≤ h * Θ := le_mul_of_one_le_right log_height_linear_family h_le_5806
  have h_loc_17854 : D + h ≤ 2 * h * Θ := by linarith only [h_loc_10102, h_le_6288]
  have h_le_1899 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) h_le_3767
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left h_loc_17854 h_ne_zero_173).trans (mul_le_mul_of_nonneg_right h_arg_1496 h_le_1899)
  have p2 : N₃ * (H * (D + h) - h * (e' * directional_polynomial_function_condition - CompatibleLieCongruences) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) lie_103
  have projection_eq_of_bracket_eq_zero : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right h_loc_2619 (mul_nonneg h_le_3767 h_le_1899)
  have bracket_quadratic_form_le : C₂ * H ≤ Θ * Θ := mul_le_mul h_loc_16224 h_arg_1496 h_ne_zero_173 h_le_3767
  have definable_formula_exists_arrays : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul bracket_quadratic_form_le h_loc_20499 first_period_eq (mul_nonneg h_le_3767 h_le_3767)
  have eva_104 : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul definable_formula_exists_arrays h_loc_2619 lie_103 (mul_nonneg (mul_nonneg h_le_3767 h_le_3767) h_le_3767)
  have definable_exists_finite_coefficient_data : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem h_loc_1916 2
  have normal_level_polynomial_bound : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul eva_104 definable_exists_finite_coefficient_data (sq_nonneg n) (by positivity)
  have definable_determinant_product_equations := mul_le_mul_of_nonneg_left normal_level_polynomial_bound (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_loc_1158 := mul_le_mul_of_nonneg_left r1 log_height_linear_family
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ h_le_5806 (by norm_num))
  have add_le_mul_add_div : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have mul_pow_add_sq_le := mul_le_mul_of_nonneg_left r2 (mul_nonneg log_height_linear_family (pow_nonneg h_le_3767 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at definable_determinant_product_equations
  rw [s1] at projection_eq_of_bracket_eq_zero
  rw [add_le_mul_add_div]
  linarith only [p2, projection_eq_of_bracket_eq_zero, f1, definable_determinant_product_equations, h_loc_1158, mul_pow_add_sq_le]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.WeightCutoffs
