import Mathlib

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open Complex MeasureTheory

open scoped RealInnerProductSpace

private lemma complex_gaussian_rewrite (y : ℝ) (b : ℂ) :
    (fun z : ℂ ↦ exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I)) =
    fun z : ℂ ↦ exp (-((2 * Real.pi * y : ℝ) : ℂ) * ‖z‖ ^ 2 +
      (-4 * Real.pi * I) * ((⟪(starRingEnd ℂ) b, z⟫ : ℝ) : ℂ)) := by
  funext z
  rw [← Complex.exp_add]
  congr 1
  have h : (⟪(starRingEnd ℂ) b, z⟫ : ℝ) = (z * b).re := by
    rw [Complex.inner]; simp [mul_comm]
  rw [h]
  push_cast
  ring

private lemma re_two_pi_mul_pos (y : ℝ) (hy : 0 < y) : 0 < (((2 * Real.pi * y : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]; positivity

theorem complex_phase_eq_real_exp (y : ℝ) (hy : 0 < y) (b : ℂ) :
    Integrable fun z : ℂ ↦ exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
      exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) := by
  rw [complex_gaussian_rewrite]
  exact GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (re_two_pi_mul_pos y hy) _ _

theorem complex_gaussian_fourier_integral (y : ℝ) (hy : 0 < y) (b : ℂ) :
    ∫ z : ℂ, exp (-((Real.pi * (2 * y) * ‖z‖ ^ 2 : ℝ) : ℂ)) *
        exp (-((2 * Real.pi * (2 * (z * b).re) : ℝ) : ℂ) * I) =
      (((2 * y)⁻¹ : ℝ) : ℂ) * exp (-((Real.pi * (2 * y⁻¹) * ‖b‖ ^ 2 : ℝ) : ℂ)) := by
  have hf := congrArg (fun g : ℂ → ℂ ↦ ∫ z, g z) (complex_gaussian_rewrite y b)
  rw [hf, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (re_two_pi_mul_pos y hy),
    Complex.finrank_real_complex]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn : ‖(starRingEnd ℂ) b‖ = ‖b‖ := Complex.norm_conj b
  rw [hn]
  norm_num
  congr 1
  · field_simp
  · congr 1
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
