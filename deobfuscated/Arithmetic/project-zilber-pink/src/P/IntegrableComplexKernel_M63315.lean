module

public import Mathlib

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology FourierTransform
open scoped ContDiff SchwartzMap

noncomputable def complex_test_function : ℝ → ℂ :=
  fun x => (((⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ)

theorem smooth_complex_test_function : ContDiff ℝ ∞ complex_test_function :=
  Complex.ofRealCLM.contDiff.comp (ContDiffBump.contDiff _)

theorem has_compact_support_test_function : HasCompactSupport complex_test_function :=
  (ContDiffBump.hasCompactSupport _).comp_left Complex.ofReal_zero

theorem continuous_complex_test_function : Continuous complex_test_function :=
  smooth_complex_test_function.continuous

theorem complex_test_function_zero : complex_test_function 0 = 1 := by
  simp [complex_test_function, ContDiffBump.one_of_mem_closedBall]

noncomputable def schwartz_test_function_1 : 𝓢(ℝ, ℂ) :=
  has_compact_support_test_function.toSchwartzMap smooth_complex_test_function

noncomputable def schwartz_test_function_2 : 𝓢(ℝ, ℂ) := 𝓕⁻ schwartz_test_function_1

noncomputable def schwartz_test_function : 𝓢(ℝ, ℂ) := 𝓕 schwartz_test_function_1

noncomputable def complex_kernel_1 : ℝ → ℂ := 𝓕⁻ complex_test_function

theorem complex_kernel_eq_continuous_map : complex_kernel_1 = ⇑schwartz_test_function_2 := by
  rw [schwartz_test_function_2, SchwartzMap.fourierInv_coe]
  rfl

theorem fourier_test_integral (u : ℝ) :
    complex_kernel_1 u = ∫ ξ : ℝ, Complex.exp (2 * π * (u * ξ) * Complex.I) * complex_test_function ξ := by
  rw [complex_kernel_1, Real.fourierInv_eq']
  simp [smul_eq_mul]

theorem integrable_complex_kernel : Integrable complex_kernel_1 := by
  rw [complex_kernel_eq_continuous_map]
  exact schwartz_test_function_2.integrable (μ := volume)

theorem integrable_abs_mul_kernel_norm :
    Integrable (fun u : ℝ => |u| * ‖complex_kernel_1 u‖) := by
  rw [complex_kernel_eq_continuous_map]
  simpa [Real.norm_eq_abs] using schwartz_test_function_2.integrable_pow_mul volume 1

theorem integral_complex_kernel : ∫ u : ℝ, complex_kernel_1 u = 1 := by
  have h1 : Integrable complex_test_function := schwartz_test_function_1.integrable
  have h2 : Integrable (𝓕 complex_test_function) := schwartz_test_function.integrable (μ := volume)
  have h3 := congrFun (continuous_complex_test_function.fourier_fourierInv_eq h1 h2) 0
  rw [Real.fourier_eq] at h3
  simpa [complex_kernel_1, complex_test_function_zero] using h3

end com_125
