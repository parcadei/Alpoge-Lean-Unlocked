module
public import P.ModularMatrix_M26446

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane

theorem coe_modular_shear_smul (M : ℕ) (τ : ℍ) :
    ((modular_matrix_2 M • τ : ℍ) : ℂ) = τ / ((M : ℂ) * τ + 1) := by
  rw [coe_specialLinearGroup_apply]
  simp [modular_matrix_2]

theorem im_le_norm_modular_denom (M : ℕ) (τ : ℍ) : (M : ℝ) * τ.im ≤ ‖(M : ℂ) * τ + 1‖ := by
  have h := Complex.abs_im_le_norm ((M : ℂ) * τ + 1)
  have has_fderiv_at_im_of_has_deriv_at : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [has_fderiv_at_im_of_has_deriv_at, abs_of_nonneg (by positivity)] at h
  exact h

private theorem im_lower_unipotent_smul (M : ℕ) (τ : ℍ) :
    (modular_matrix_2 M • τ : ℍ).im = τ.im / Complex.normSq ((M : ℂ) * τ + 1) := by
  rw [← UpperHalfPlane.coe_im, coe_modular_shear_smul, Complex.div_im]
  have twisted_real_part_cosine_bound : ((M : ℂ) * τ + 1).re = (M : ℝ) * τ.re + 1 := by simp
  have has_fderiv_at_im_of_has_deriv_at : ((M : ℂ) * τ + 1).im = (M : ℝ) * τ.im := by simp
  rw [twisted_real_part_cosine_bound, has_fderiv_at_im_of_has_deriv_at, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  field_simp
  ring

theorem modular_shear_im_lower_bound (M : ℕ) (hM : 1 ≤ M) (τ : ℍ)
    (h : |(M : ℝ) * τ.re + 1| ≤ M * τ.im) :
    1 / (2 * (M : ℝ) ^ 2 * τ.im) ≤ (modular_matrix_2 M • τ : ℍ).im := by
  have hy : 0 < τ.im := τ.im_pos
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : Complex.normSq ((M : ℂ) * τ + 1) = ((M : ℝ) * τ.re + 1) ^ 2 + ((M : ℝ) * τ.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp
    ring
  have hsq : ((M : ℝ) * τ.re + 1) ^ 2 ≤ ((M : ℝ) * τ.im) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpos : 0 < Complex.normSq ((M : ℂ) * τ + 1) := by
    rw [hN]
    have : 0 < ((M : ℝ) * τ.im) ^ 2 := by positivity
    positivity
  rw [im_lower_unipotent_smul, div_le_div_iff₀ (by positivity) hpos, hN]
  nlinarith

end Corollaries_1
