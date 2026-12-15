import P.UniformBoxBoundsOfConstants_M92681
import P.GaussianEvenMoment_M11322

section

noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
open Ari_102

theorem integral_constant_eq_three : integral_constant = 3 := by
  have h := Ari_102.gaussian_even_moment 2
  norm_num [Nat.doubleFactorial] at h
  simpa [Ari_102.integral_constant] using h

theorem integral_constant_pi_bound : (3 + 4 * √integral_constant) * Real.pi ≤ 2000 := by
  rw [integral_constant_eq_three]
  have s0 : 0 ≤ √(3 : ℝ) := Real.sqrt_nonneg 3
  have s2 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s : √(3 : ℝ) ≤ 2 := by nlinarith
  have h := mul_le_mul (by linarith : 3 + 4 * √(3 : ℝ) ≤ 11) Real.pi_le_four
                             Real.pi_pos.le (by norm_num)
  linarith

theorem uniform_box_bounds {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) : d.UniformBoxBounds 2000 :=
  uniform_box_bounds_of_constants d integral_constant_pi_bound (by norm_num)

end ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
