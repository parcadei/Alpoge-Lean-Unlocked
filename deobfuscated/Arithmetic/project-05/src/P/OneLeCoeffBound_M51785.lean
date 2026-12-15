module
public import P.PolynomialLogBound_M17103
import P.ToricDedekindCorollary_M55729

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

open Polynomial

namespace polynomial_log_bound_1

theorem one_le_coeff_bound {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem log_max_one_abs_le {c : ℤ} {H : ℕ} (hle_101 : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hle_101 hcR)

end polynomial_log_bound_1

open polynomial_log_bound_1 in
theorem polynomial_log_estimate : polynomial_log_bound_1 := by
  intro T hT f hsep hd H n hH a b hab eva_108
  set d := f.natDegree
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have hle_101 := one_le_coeff_bound eq_zero_of_rat_mul_integral hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := w_arith.FinitePolynomialEstimates.separable_polynomial_bound_of_ridout (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => log_max_one_abs_le hle_101 (hH i)) hab eva_108
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
