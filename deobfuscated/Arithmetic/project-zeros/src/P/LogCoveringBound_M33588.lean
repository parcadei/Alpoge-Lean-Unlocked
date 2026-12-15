module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses

theorem log_covering_bound {extension_set_of_finset R B B₁ κ : ℝ} (hc : 100 ≤ extension_set_of_finset) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (h_le_1469 : κ ≤ 1) :
    extension_set_of_finset + extension_set_of_finset * (2 * extension_set_of_finset * R + 4) * Real.log (2 * (2 * extension_set_of_finset * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (extension_set_of_finset * (4 * extension_set_of_finset * R + 10) * Real.log (2 * (4 * extension_set_of_finset * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (extension_set_of_finset * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * extension_set_of_finset ^ 3 * R * Real.log (100 * extension_set_of_finset * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < extension_set_of_finset := by linarith
  have hlo_118 : 0 < R := by linarith
  have hcR : 100 ≤ extension_set_of_finset * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * extension_set_of_finset * R + 4), hrw (4 * extension_set_of_finset * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have matrix_geometry_eq : 3 ≤ D := by linarith
  set X := 100 * extension_set_of_finset * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * extension_set_of_finset * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a harnack_imaginary_part polynomial_differentiation
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have h_le_4943 : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have coefficient_norm_4 : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨h_le_3916, l1⟩ := hbound (2 * extension_set_of_finset * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨h_loc_5984, exists_square_decomposition_of_quartic⟩ := hbound (4 * extension_set_of_finset * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨h_arg_311, exi_119⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * extension_set_of_finset * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * extension_set_of_finset * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have h_le_2234 : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : extension_set_of_finset ≤ extension_set_of_finset * L ^ 2 := by nlinarith
  have t1 : extension_set_of_finset * (2 * extension_set_of_finset * R + 4) * a1 ^ 2 ≤ extension_set_of_finset * (2 * extension_set_of_finset * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : extension_set_of_finset * (4 * extension_set_of_finset * R + 10) * a2 ≤ extension_set_of_finset * (4 * extension_set_of_finset * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have matrix_submodule_bound_combined : extension_set_of_finset * R * a3 ≤ extension_set_of_finset * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (extension_set_of_finset * R) ≤ extension_set_of_finset * (extension_set_of_finset * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have integral_base_of_positive_level : extension_set_of_finset * L ^ 2 * (10 * extension_set_of_finset * R + 2 * R + 25) ≤ extension_set_of_finset * L ^ 2 * (100 * extension_set_of_finset ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level]

theorem combined_error_le {extension_set_of_finset E κ δ : ℝ} (hc : 100 ≤ extension_set_of_finset) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (h_loc_10344 : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((extension_set_of_finset + 1) * E + 3 * δ) + (extension_set_of_finset * E + 3 * δ) + 2 * ((extension_set_of_finset + 1) * κ + 3 * δ) ≤
      10 * extension_set_of_finset * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end com_125.Field.Quantitative_1.ScaleStepHypotheses
