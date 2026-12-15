module
public import P.NumberFieldAbsoluteValueComparison_M76883

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1
open MeasureTheory w_arith.V.EffectiveForm_1

namespace growth_condition_of_lift_and_measure_bound

theorem evaluate_dyadic_constant (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end growth_condition_of_lift_and_measure_bound

theorem finite_measure_of_fourier_moment (hK : torus_measure_power_bound) (hR : measure_bound_of_finite_measure_bound) (hT : cubic_fourier_moment_identity_1)
    (hC : number_field_absolute_value_comparison_3) : growth_condition_of_lift_and_measure_bound := by
  intro G G' hG h_loc_18314 n N hN a
  have hbound := hK _ (hR G h_loc_18314)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [growth_condition_of_lift_and_measure_bound.evaluate_dyadic_constant] at h
  rw [hT]
  refine h.trans ?_
  unfold fourier_energy
  gcongr
  exact hC G G' hG n

end w_arith.PolynomialMeasure_10.PrimeAverages_1
