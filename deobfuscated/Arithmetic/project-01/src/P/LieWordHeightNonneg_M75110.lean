import P.ValuativeMatrix_M72626

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.RelativeForm_1 NumberField Module
open AbcStatement_1 (ht)

private theorem logarithmic_field_height_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold logarithmic_field_height
  positivity

private theorem lie_word_height_nonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ height_1 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_1
  linarith

private theorem cubic_le_power_growth (b : ℕ) : 100 * (b + 1) ^ 3 ≤ power_growth_bound 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = power_growth_bound 0 b := by simp only [power_growth_bound]; ring

private theorem power_growth_le_comparison (hF : siegel_generator_iteration_bounds) (b : ℕ) : power_growth_bound 0 b ≤ hom_congruence_of_trace_nondegenerate 0 2 b := by
  have h := ((hF 0).2.2 (power_growth_bound 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem mixed_cubic_le_comparison (hF : siegel_generator_iteration_bounds) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ hom_congruence_of_trace_nondegenerate 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ power_growth_bound 0 g := cubic_le_power_growth g
    _ ≤ hom_congruence_of_trace_nondegenerate 0 2 g := power_growth_le_comparison hF g

theorem number_field_polynomial_finset_bound : valuative_matrix_polynomial_condition := by
  intro hF F _ _ K W g γ _ c J hK hW blo_104
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) := by
    exact_mod_cast mixed_cubic_le_comparison hF hK hW
  have he := logarithmic_field_height_nonneg F
  have hh := lie_word_height_nonneg c
  have hL : (0 : ℝ) ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * logarithmic_field_height F
      ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * logarithmic_field_height F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := blo_104

end w_arith.FixedDegree_1
