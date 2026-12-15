module
public import P.FiniteEvaluationCondition_M00949

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

namespace exists_bounded_bezout_identity

private lemma abs_coeff_le_mul_bound {f : ℤ[X]} {r H : ℕ} (hr : 1 ≤ r) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |f.coeff i| ≤ ((r * H : ℕ) : ℤ) :=
  (hH i).trans (by exact_mod_cast Nat.le_mul_of_pos_left H hr)

private lemma abs_coeff_derivative_le {f : ℤ[X]} {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(derivative f).coeff i| ≤ ((f.natDegree * H : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hi : f.natDegree < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hi
    have h1 : |((i : ℤ) + 1)| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : ((i + 1 : ℕ) : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hi
    calc |f.coeff (i + 1) * ((i : ℤ) + 1)| = |f.coeff (i + 1)| * ((i + 1 : ℕ) : ℤ) := by
          rw [abs_mul, h1]
      _ ≤ (H : ℤ) * (f.natDegree : ℤ) :=
          mul_le_mul (hH _) h2 (by positivity) (by positivity)
      _ = ((f.natDegree * H : ℕ) : ℤ) := by push_cast; ring

private lemma factorial_exponential_bound (r H : ℕ) :
    (r + (r - 1)).factorial * (r * H) ^ (r + (r - 1)) ≤ integer_polynomial_height_1 r H := by
  unfold integer_polynomial_height_1
  have hle : r + (r - 1) ≤ 2 * r := by omega
  refine Nat.mul_le_mul (Nat.factorial_le hle) ?_
  calc (r * H) ^ (r + (r - 1)) ≤ (r * H + 1) ^ (r + (r - 1)) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r * H + 1) ^ (2 * r) := Nat.pow_le_pow_right (Nat.succ_pos _) hle

end exists_bounded_bezout_identity

open exists_bounded_bezout_identity in
theorem bounded_bezout_of_resultant (hB : resultant_derivative_bezout) (hA : resultant_abs_bound) : exists_bounded_bezout_identity := by
  intro f hsep hr H hH
  obtain ⟨eva_108, u, w, huw⟩ := hB f hsep hr
  refine ⟨u, w, _, eva_108, ?_, huw⟩
  have hD := hA f (derivative f) f.natDegree (f.natDegree - 1) (f.natDegree * H) le_rfl
    (natDegree_derivative_le f) (abs_coeff_le_mul_bound hr hH) (abs_coeff_derivative_le hH)
  exact hD.trans (by exact_mod_cast factorial_exponential_bound f.natDegree H)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
