module

public import P.NormComplexKernelLe_M47649
public import P.DirichletTermEqMulCpow_M08186
public import P.VerticalIntegralResidueFormula_M89481
public import P.DerivationBoundOfGaussValuation_M95309
public import P.MemBoxOfWeightGap_M20260

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem admissible_shift_of_expansion (h_loc_20222 : com_125.measure_profile_condition sh) (hD : Nonempty (FiniteComplexExpansion sh)) : is_admissible_shift sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, integral_finset⟩ := shift_profile_error_bound h_loc_20222 K0
  obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := D.vertical_integral_norm_le
  refine ⟨120 * |C1| + |card_common_zeros_le_of_not_dvd| + 1, fun σ ξ hξ => ?_⟩
  have h_ne_zero_246 : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with h_loc_9194
  have h_loc_5968 : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have h_le_4894 : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.evaluate_complex_expansion σ ξ h (3 / 5 + t * I) with blo_104
  have hP := D.has_sum_integral_dirichlet_kernel h_loc_20222 σ h_ne_zero_246 hh
  have hP' : HasSum (fun pj : ℕ × ℕ => prime_pair_shift sh σ pj * log_deriv_kernel ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = complex_kernel_3 ξ h 1 / Fintype.card G + J := D.vertical_integral_residue_formula σ h_ne_zero_246 hh
  have h_loc_484 : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : complex_kernel_3 ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [complex_kernel_one hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := integral_finset σ ξ h z.re hξ hh h_le_4894 hP'
  have hl := finite_group_eq σ ξ h hξ hh h_le_4894
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg h_ne_zero_246.le _
  have exh_100 : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) h_ne_zero_246.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have abv_100 : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, abv_100]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [h_loc_9194, ← Real.rpow_add h_ne_zero_246]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [h_loc_9194, ← Real.rpow_sub h_ne_zero_246]
    norm_num
  have spe_100 : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have finite_prime_condition_of_max_valuation_diff : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg h_ne_zero_246.le _
  have hle_124 : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have evr_100 : |shift_profile_1 sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |shift_profile_1 sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            hle_124
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have blm_100 : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |card_common_zeros_le_of_not_dvd| * ξ ^ (9 / 10 : ℝ) := by
    have integral_polynomial_hypothesis_of_aux_conditions : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [h_loc_484]
      ring
    have eval_zero_combination_eq_sq : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have h_loc_14860 : |J.re| ≤ |card_common_zeros_le_of_not_dvd| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ card_common_zeros_le_of_not_dvd * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |card_common_zeros_le_of_not_dvd| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self card_common_zeros_le_of_not_dvd) hX) hh.le
        _ = |card_common_zeros_le_of_not_dvd| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |card_common_zeros_le_of_not_dvd| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left spe_100 (abs_nonneg card_common_zeros_le_of_not_dvd)
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |card_common_zeros_le_of_not_dvd| * ξ ^ (9 / 10 : ℝ) := add_le_add (eval_zero_combination_eq_sq.trans finite_prime_condition_of_max_valuation_diff) h_loc_14860
  calc |shift_profile_1 sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |shift_profile_1 sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |card_common_zeros_le_of_not_dvd| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add evr_100 blm_100
    _ = (120 * |C1| + |card_common_zeros_le_of_not_dvd| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end ExtendedRiemannHypothesis_1
