import Mathlib
import P.MatrixFieldExtensionCondition_M28022
import P.FgAdjoinAndIsTranscendenceBasis_M19245
set_option autoImplicit false

namespace MatrixSubmoduleGeometry

private lemma log_two_mul_pow_add_one_le (n : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    Real.log (2 * M ^ n + 1) ≤ 2 + n * M := by
  have h_lt_1269 : 0 < M := by linarith
  have ten_101 : (1 : ℝ) ≤ M ^ n := one_le_pow₀ hM
  have h1 : Real.log (2 * M ^ n + 1) ≤ Real.log (3 * M ^ n) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h4 : Real.log M ≤ M := by
    have := Real.log_le_sub_one_of_pos h_lt_1269
    linarith
  have h5 : (n : ℝ) * Real.log M ≤ n * M := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg n)
  linarith

theorem logarithmic_bound_4 : intermediate_field_matrix_condition_9 := by
  intro n R₀ hR hκ
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 90 * (2 * 2 ^ n * (n + 1) + 3) + 2 := ⟨_, rfl⟩
  refine ⟨1 + K * n + 3 * n, PolynomialMatrix_4.valuation_comparison_of_relations hR (by rw [hK]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), ?_⟩
  clear hκ hR
  intro d η s hη hs
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * 2 ^ n * d * (n + 2 + η) + 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ 90 * s * B := by rw [hB]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈90 * s * B⌉₊ + 1 := ⟨_, rfl⟩
  have h_loc_13757 : (M : ℝ) = ⌈90 * s * B⌉₊ + 1 := by rw [hM]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by
    rw [h_loc_13757]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ⌈90 * s * B⌉₊)]
  have h_le_6626 : 90 * s * B ≤ M := by
    rw [h_loc_13757]; linarith [Nat.le_ceil (90 * s * B)]
  have h_loc_1924 : (M : ℝ) ≤ 90 * s * B + 2 := by
    rw [h_loc_13757]; linarith [Nat.ceil_lt_add_one hB0]
  refine ⟨M, by omega, ?_, ?_⟩
  · have exh_100 := log_two_mul_pow_add_one_le n hM1
    have h_le_2791 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    have e2 : (2 + n * M + η : ℝ) ≤ (n + 2 + η) * M := by
      have : η ≤ η * M := by nlinarith
      nlinarith
    have e1 : 2 * 2 ^ n * (d : ℝ) * (Real.log (2 * (M : ℝ) ^ n + 1) + η)
        ≤ 2 * 2 ^ n * d * ((n + 2 + η) * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have spe_100 : (M : ℝ) * B ≤ M ^ 2 / (90 * s) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have finite_prime_condition_of_max_valuation_diff : 2 * 2 ^ n * (d : ℝ) * ((n + 2 + η) * M) + 2 < M * B := by
      rw [hB]; nlinarith
    linarith
  · obtain ⟨X, hX⟩ : ∃ X : ℝ, X = d + η + s + 2 := ⟨_, rfl⟩
    rw [← hX]
    have hX2 : 2 ≤ X := by rw [hX]; linarith
    have h_loc_24386 : 0 ≤ X := by linarith
    have h_le_4943 : 8 ≤ X ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 3
      norm_num at this
      linarith
    have h_le_5856 : 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hX2 2
      norm_num at this
      linarith
    have a1 : (n : ℝ) + 2 + η ≤ (n + 1) * X := by nlinarith
    have a2 : (d : ℝ) * (n + 2 + η) ≤ X * ((n + 1) * X) :=
      mul_le_mul (by rw [hX]; linarith) a1 (by positivity) h_loc_24386
    have hBX : B ≤ (2 * 2 ^ n * (n + 1) + 3) * X ^ 2 := by
      have : 2 * 2 ^ n * ((d : ℝ) * (n + 2 + η)) ≤ 2 * 2 ^ n * (X * ((n + 1) * X)) :=
        mul_le_mul_of_nonneg_left a2 (by positivity)
      rw [hB]; nlinarith
    have hsB : s * B ≤ X * ((2 * 2 ^ n * (n + 1) + 3) * X ^ 2) :=
      mul_le_mul (by rw [hX]; linarith) hBX (by rw [hB]; positivity) h_loc_24386
    have analytic_differentiability_14 : (M : ℝ) ≤ K * X ^ 3 := by
      rw [hK]; push_cast; nlinarith
    have hKX : (K : ℝ) ≤ X ^ K := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
      exact h1.trans (pow_le_pow_left₀ (by norm_num) hX2 K)
    have h_loc_12930 : (M : ℝ) ^ n ≤ (X ^ K) ^ n * (X ^ 3) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (analytic_differentiability_14.trans
        (mul_le_mul_of_nonneg_right hKX (by positivity))) n
    rw [pow_add, pow_add, pow_one, pow_mul, pow_mul]
    have : 0 ≤ (M : ℝ) ^ n := by positivity
    nlinarith

end MatrixSubmoduleGeometry

