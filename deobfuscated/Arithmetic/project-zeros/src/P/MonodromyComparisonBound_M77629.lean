module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.GaloisLogMeasure

theorem monodromy_comparison_bound (d CartierOperator exists_nonvanishing_differentiable_multiplier h_loc_24946 : ℝ) (hd : 1 ≤ d) (h_le_745 : 1 ≤ CartierOperator) (h_loc_21661 : 1 ≤ exists_nonvanishing_differentiable_multiplier) (h_loc_4966 : 0 ≤ h_loc_24946) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq h_loc_24168 m h_loc_2072 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + CartierOperator * Real.log x →
      0 ≤ h_loc_24168 → h_loc_24168 ≤ exists_nonvanishing_differentiable_multiplier * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ h_loc_2072 → h_loc_2072 ≤ h_loc_24946 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * h_loc_24168 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          h_loc_2072 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have has_matrix_derivative_at_ratio : 0 ≤ d := by linarith
  have h_le_1703 : 0 ≤ CartierOperator := by linarith
  have h_le_3565 : 0 ≤ exists_nonvanishing_differentiable_multiplier := by linarith
  set C : ℝ := 210 * CartierOperator ^ 2 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) + 44 * d * CartierOperator * h_loc_24946 with h_loc_13171
  have analytic_geometry : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq h_loc_24168 m h_loc_2072 h_lt_1202 hlq h_le_6111 h_loc_17006 hm0 hm h_le_8436 h_le_4437
  have h_loc_22074 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have h_le_1393 : 4 ≤ y := by nlinarith
  have h_loc_14410 : C ≤ y := by nlinarith
  have exh_100 : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have hle_124 : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_loc_3591 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_le_5245 : 1 ≤ CartierOperator * y := by nlinarith
  have hq : lq ≤ 3 * CartierOperator * y := by nlinarith
  have int_109 : h_loc_24168 ≤ 2 * exists_nonvanishing_differentiable_multiplier * y := by nlinarith
  have h_loc_12911 : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * h_loc_24168 + 1) ≤ 11 * d * exists_nonvanishing_differentiable_multiplier * y ^ 3 := by
    have hA : d * m * h_loc_24168 ≤ d * (5 * y ^ 4) * (2 * exists_nonvanishing_differentiable_multiplier * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_loc_12911 has_matrix_derivative_at_ratio) int_109 h_le_6111 (by positivity)
    have h_le_7323 : 1 ≤ d * exists_nonvanishing_differentiable_multiplier := one_le_mul_of_one_le_of_one_le hd h_loc_21661
    have h_loc_5651 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * exists_nonvanishing_differentiable_multiplier * y ^ 5 := one_le_mul_of_one_le_of_one_le h_le_7323 h_loc_5651
    have hQ : 1 ≤ 11 * d * exists_nonvanishing_differentiable_multiplier * y := by
      have := one_le_mul_of_one_le_of_one_le h_le_7323 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * exists_nonvanishing_differentiable_multiplier * y ^ 5) ≤ 11 * (d * exists_nonvanishing_differentiable_multiplier * y ^ 5) * (11 * d * exists_nonvanishing_differentiable_multiplier * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * h_loc_24168 + 1 ≤ (11 * d * exists_nonvanishing_differentiable_multiplier * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * h_loc_24168 + 1) ≤ Real.sqrt ((11 * d * exists_nonvanishing_differentiable_multiplier * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * exists_nonvanishing_differentiable_multiplier * y ^ 3 := Real.sqrt_sq (by positivity)
  have det_eq_weight_two_minor : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * CartierOperator * y ^ 3 := by
    have h_loc_14592 : 1 ≤ y ^ 2 := by linarith
    have h_loc_7969 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ CartierOperator * y ^ 2 := mul_le_mul_of_nonneg_right h_le_745 (by positivity)
    have e2 : CartierOperator * y ≤ CartierOperator * (y * y) := mul_le_mul_of_nonneg_left (by linarith) h_le_1703
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * CartierOperator * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * CartierOperator * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have h_le_6333 : 1 ≤ 22 * d * CartierOperator := by
      have := one_le_mul_of_one_le_of_one_le hd h_le_745
      linarith
    have h3 : 22 * d * CartierOperator * y ^ 2 ≤ 22 * d * CartierOperator * y ^ 2 * (22 * d * CartierOperator) :=
      le_mul_of_one_le_right (by positivity) h_le_6333
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * CartierOperator * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * CartierOperator * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * CartierOperator * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * CartierOperator * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * CartierOperator * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * CartierOperator * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * h_loc_24168 + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * CartierOperator * y) * (1 + 2 * (3 * CartierOperator * y)) := by
    have h := mul_le_mul hq hq h_lt_1202 (by positivity)
    linarith
  have hT := add_le_add hs1 det_eq_weight_two_minor
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * CartierOperator * y) * (1 + 2 * (3 * CartierOperator * y))) :=
    mul_le_mul h_loc_12911 hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : h_loc_2072 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      h_loc_24946 * (2 * (y ^ 2) ^ 2) * (22 * d * CartierOperator * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_le_4437 (by positivity)) det_eq_weight_two_minor (by positivity) (by positivity)
  have hK : 0 ≤ 30 * CartierOperator * y ^ 8 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) := by positivity
  have h7 : 1 + 6 * CartierOperator * y ≤ 7 * CartierOperator * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * CartierOperator * y) * (1 + 2 * (3 * CartierOperator * y))) *
      (11 * d * exists_nonvanishing_differentiable_multiplier * y ^ 3 + 22 * d * CartierOperator * y ^ 3) ≤
      210 * CartierOperator ^ 2 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) * y ^ 9 :=
    calc _ = 30 * CartierOperator * y ^ 8 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) * (1 + 6 * CartierOperator * y) := by ring
      _ ≤ 30 * CartierOperator * y ^ 8 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) * (7 * CartierOperator * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : h_loc_24946 * (2 * (y ^ 2) ^ 2) * (22 * d * CartierOperator * y ^ 3) ≤ 44 * d * CartierOperator * h_loc_24946 * y ^ 9 :=
    calc _ = 44 * d * CartierOperator * h_loc_24946 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * CartierOperator * h_loc_24946 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have abv_100 : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right h_loc_14410 (by positivity)
  have h_loc_9582 : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have h_loc_102 : 210 * CartierOperator ^ 2 * (11 * d * exists_nonvanishing_differentiable_multiplier + 22 * d * CartierOperator) * y ^ 9 + 44 * d * CartierOperator * h_loc_24946 * y ^ 9 = C * y ^ 9 := by
    rw [h_loc_13171]; ring
  linarith

end ExtendedRiemannHypothesis_1.GaloisLogMeasure

end
