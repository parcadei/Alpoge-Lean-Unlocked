module

public import P.TwoPowQuarticCoordinateLe_M97598
public import P.RpowMulSeventhLe_M42641

@[expose] public section

open scoped NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound

open ExtendedRiemannHypothesis_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_uniform_galois_estimate (w₀ : FlatUltrafilterModel L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_loc_4690 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ h_arg_60 : ℝ, x ^ 2 ≤ h_arg_60 →
    h_arg_60 ≤ 2 * x ^ 2 + smooth_mollifier_commutator_deriv_bound w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * h_arg_60 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * h_arg_60 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M)
          (h * W * h_arg_60 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (ultrafilter_element_weight w₀ ϖ) eL + quartic_coordinate A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ quartic_coordinate A x / (64 * n) *
          (auxiliary_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (eventual_branched_fiber_bound N n M)
            (h * W * h_arg_60 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (ultrafilter_element_weight w₀ ϖ) eL + quartic_coordinate A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with h_arg_11332
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set has_scaled_derivative_denominators := ultrafilter_element_weight w₀ ϖ with h_loc_4856
  set valuation_comap_is_equiv := smooth_mollifier_commutator_deriv_bound w₀ ϖ with h_arg_13454
  have h_le_2677 : 0 ≤ valuation_comap_is_equiv := by
    have : 0 ≤ Real.log (max (algebraic_integer_scale w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [h_arg_13454, smooth_mollifier_commutator_deriv_bound]
    linarith
  set decode_assignment : ℝ := 3 + valuation_comap_is_equiv + |C| + δ with number_field_polynomial_4
  set E2 : ℝ := 3000 * d * decode_assignment + |has_scaled_derivative_denominators| * (4000 * d + 50) + 2 * |has_scaled_derivative_denominators| + 3 + (4 * A + 25) with double_block_equiv_1
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have h_le_768 : 0 ≤ decode_assignment := by positivity
  have h_loc_17808 : decode_assignment ≤ E2 := by
    have : decode_assignment ≤ 3000 * d * decode_assignment := le_mul_of_one_le_left h_le_768 (by linarith)
    have := abs_nonneg has_scaled_derivative_denominators
    have : 0 ≤ |has_scaled_derivative_denominators| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W polynomial_condition_6 polynomial_compatibility_6 h h_le_3732 h_mem_2369 h_arg_60 h_loc_10040 h_le_5399 ν h_loc_5653 hν eL h_le_261 h_le_4183
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_le_7097 : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have h_loc_8646 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_loc_23407 : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have h_loc_18170 : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have h_le_4575 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    rpow_mul_seventh_le hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have log_height_linear_family : 0 ≤ h := by linarith
  rw [rpow_hundred_mul hx0.le]
  set S : ℝ := x ^ c₀ with h_loc_17124
  set P : ℝ := x ^ |aQ| with h_loc_20177
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with h_loc_10744
  have h_lt_867 : S ^ 50 ≤ h := h_mem_2369
  set δ' : ℝ := δ / (1000 * d) with prime_measure_eq_3
  have parameter_le : 0 ≤ δ' := by positivity
  have h_loc_22337 : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := mul_sq_le_sq_of_growth hx1 hB0 (by linarith) h_loc_23407 hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have h_ne_zero_699 : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have h_lt_1202 : 0 ≤ h_arg_60 := le_trans (by positivity) h_loc_10040
  have h_loc_23481 := quadratic_error_scale_bound (by linarith) log_height_linear_family h_loc_8646 hx1 hβ₀ h_loc_4690 polynomial_condition_6 h_loc_10040 parameter_le key
  have h_loc_23526 := log_modulus_upper_estimate (C := C) (by linarith) hKP log_height_linear_family h_loc_8646 h_loc_18170 h_ne_zero_699 polynomial_compatibility_6 h_lt_1202 h_le_5399 h_le_2677 parameter_le h_loc_22337
  obtain ⟨ha0, harnack_imaginary_part, h_le_4089⟩ := branched_fiber_reciprocal_bounds hK1
  have hY := seventh_power_scale_bound (has_scaled_derivative_denominators := has_scaled_derivative_denominators) (A := A) (eL := eL) exists_normalized_moment_derivative h_loc_8646 h_loc_18170 hx1 hxS h_le_4575 hP1 ha0 harnack_imaginary_part
    (le_trans h_le_4089 hKP) h_loc_23481 h_loc_23526 h_le_768 h_le_3732 h_loc_5653 hν h_le_261 h_le_4183 hA h_le_7097
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) log_height_linear_family
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have exists_square_decomposition_of_quartic : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left h_lt_867 (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have h_le_8066 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) log_height_linear_family
  refine ⟨h_loc_23481, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * decode_assignment ≤ h * S * S := by
      have h_le_2687 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) h_le_4575
      exact mul_le_mul (mul_le_mul_of_nonneg_left h_le_2687 log_height_linear_family) (le_trans h_loc_17808 (le_trans h_le_7097 hxS)) h_le_768
        (by positivity)
    have exists_square_decomposition_of_quartic : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) log_height_linear_family
    linarith
  · set Y := auxiliary_error_bound d n (eventual_branched_fiber_bound N n M) (h * W * h_arg_60 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν has_scaled_derivative_denominators eL + quartic_coordinate A x * S ^ 46 with h_loc_21456
    have pair_eq_code_of_equality : 0 ≤ (2 : ℝ) ^ quartic_coordinate A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ quartic_coordinate A x / (64 * n) ≤ S ^ 2 :=
      pow_quartic_div_le_sq hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) h_loc_8646
    rcases le_total Y 0 with h_mem_1528 | h_mem_1528
    · have l1 : (2 : ℝ) ^ quartic_coordinate A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos pair_eq_code_of_equality h_mem_1528
      have exists_square_decomposition_of_quartic : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ quartic_coordinate A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY h_mem_1528 (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.local_sum_add_base_le_bound
