import Mathlib

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.RingFinset

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private noncomputable def laurent_series_transform (f : R⸨X⸩) : R⸨X⸩ :=
  HahnSeries.single (1 : ℤ) (1 : R) * LaurentSeries.derivative R f

private lemma coeff_euler_derivation (f : R⸨X⸩) (n : ℤ) : (laurent_series_transform f).coeff n = (n : R) * f.coeff n := by
  rw [laurent_series_transform, HahnSeries.coeff_single_mul, one_mul, laurent_derivative_coeff]
  simp

private lemma support_laurent_transform_subset (f : R⸨X⸩) : (laurent_series_transform f).support ⊆ f.support := by
  intro n hn
  rw [HahnSeries.mem_support] at hn ⊢
  intro h
  apply hn
  rw [coeff_euler_derivation, h, mul_zero]

private lemma derivation_mul (f g : R⸨X⸩) : laurent_series_transform (f * g) = laurent_series_transform f * g + f * laurent_series_transform g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_euler_derivation,
    HahnSeries.coeff_mul_left' f.isPWO_support (support_laurent_transform_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (support_laurent_transform_subset g), HahnSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [coeff_euler_derivation, coeff_euler_derivation, ← hij.2.2]
  push_cast
  ring

private lemma derivative_eq_smul_transform (f : R⸨X⸩) :
    LaurentSeries.derivative R f = HahnSeries.single (-1 : ℤ) (1 : R) * laurent_series_transform f := by
  rw [laurent_series_transform, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurent_derivative_mul (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) =
      LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  rw [derivative_eq_smul_transform (f * g), derivation_mul, derivative_eq_smul_transform f, derivative_eq_smul_transform g]
  ring

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.archimedean_height_hypothesis.RingFinset
