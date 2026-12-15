module
public import P.LogMulLeOfFactorialBound_M96641

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1

theorem matrix_parameter_inequality {h N M L P C D NaturalMatrixEmbedding h_arg_120 n T eta_100 : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * NaturalMatrixEmbedding) (h_loc_3752 : 0 ≤ NaturalMatrixEmbedding) (h_loc_16208 : 0 ≤ h_arg_120)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ eta_100) (hT : T ^ 6 * eta_100 * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1) + h) + T ^ 6 * eta_100) +
        3 * T ^ 6 * eta_100 ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) := by
  have lie_103 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have first_period_eq : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have analytic_geometry : 0 ≤ C := by linarith
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have h_ne_zero_368 : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le lie_103) first_period_eq) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * NaturalMatrixEmbedding := by
    have h_le_8314 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg lie_103 hP0) hK0
    have := mul_le_mul_of_nonneg_left hD h_le_8314
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * NaturalMatrixEmbedding) := this
      _ = h * N * M * (1200 * n + 1) * P * NaturalMatrixEmbedding := by ring
  have h_loc_7959 : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have h_le_8171 : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_le_3653 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg lie_103 hP0) hh.le
    have := mul_le_mul_of_nonneg_left h_loc_7959 h_le_3653
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have matrix_submodule_eq : 0 ≤ T ^ 6 * eta_100 := mul_nonneg (by positivity) hlg
  have h_iff_20 : T ^ 6 * eta_100 ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_le_7050 : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * eta_100) + 3 * (T ^ 6 * eta_100) ≤ h * N * M * (1200 * n + 1) * P := by
    have hlo_162 : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left h_le_8171 (mul_nonneg lie_103 hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * eta_100) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left h_iff_20 lie_103
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left h_le_7050 hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have le_one_sub_inv_mul : 0 ≤ N * h := mul_nonneg lie_103 hh.le
    linarith
  have hE : 0 ≤ NaturalMatrixEmbedding + n * h_arg_120 + n := by nlinarith [mul_nonneg form_nonneg_of_mem h_loc_16208]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) :=
    mul_nonneg (mul_nonneg hh.le lie_103) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have combine_arithmetic_bounds : NaturalMatrixEmbedding + 1202 * n * C * (h_arg_120 + 1) + 2 ≤ 1562500 * (C + 1) * (NaturalMatrixEmbedding + n * h_arg_120 + n) := by
    nlinarith [mul_nonneg analytic_geometry h_loc_3752, mul_nonneg (mul_nonneg form_nonneg_of_mem analytic_geometry) h_loc_16208, mul_nonneg form_nonneg_of_mem h_loc_16208,
      mul_nonneg form_nonneg_of_mem analytic_geometry]
  have hfin := mul_le_mul_of_nonneg_left combine_arithmetic_bounds h_ne_zero_368
  have spe_100 : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1))) =
      1202 * n * C * (h_arg_120 + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have finite_prime_condition_of_max_valuation_diff : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1) + h) +
      T ^ 6 * eta_100) + 3 * T ^ 6 * eta_100 = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_arg_120 + 1))) + N * (P * h) +
      (N * (T ^ 6 * eta_100) + 3 * (T ^ 6 * eta_100)) := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : h * N * M * (1200 * n + 1) * P * (NaturalMatrixEmbedding + 1202 * n * C * (h_arg_120 + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * NaturalMatrixEmbedding + 1202 * n * C * (h_arg_120 + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [finite_prime_condition_of_max_valuation_diff, spe_100]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate.RealGrowth_1
