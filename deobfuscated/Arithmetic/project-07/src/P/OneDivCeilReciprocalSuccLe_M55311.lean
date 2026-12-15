module

public import P.NumberFieldAbsoluteValueComparison_M76883

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

namespace measure_bound_of_finite_measure_bound

theorem one_div_ceil_reciprocal_succ_le {ε : ℝ} (hε : 0 < ε) : (1 / ((⌈1 / ε⌉₊ : ℕ) + 1) : ℝ) ≤ ε := by
  have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hpos]
  rw [div_le_iff₀ hε] at h1
  nlinarith

end measure_bound_of_finite_measure_bound

open measure_bound_of_finite_measure_bound in
theorem finite_measure_estimate_1 : measure_bound_of_finite_measure_bound := by
  intro K hK ε hε N hN s c
  have lie_103 : 0 < N := hN
  have h_loc_18314 := hK ⌈1 / ε⌉₊ N lie_103 s c
    ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (N : ℤ) (2 * N)).filter
      fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c) (by
    intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
    exact ⟨fun i => Finset.mem_Icc.mp (hx.1 i), hx.2⟩)
  refine h_loc_18314.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (one_div_ceil_reciprocal_succ_le hε)

end w_arith.PolynomialMeasure_10.PrimeAverages_1
