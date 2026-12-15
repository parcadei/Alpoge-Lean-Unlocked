import P.Core_M19703

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
open w_arith.AllDegreesForm_1

namespace unimodular_tuple_degree_lower_bound

theorem log_two_mul_mul_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end unimodular_tuple_degree_lower_bound

theorem prime_bound_of_recursive_weight (recursive_weight_bound : NumberFieldPrimeMeasures.number_field_prime_condition_8) : unimodular_tuple_degree_lower_bound := by
  intro A k E e he hR
  have h := recursive_weight_bound A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := unimodular_tuple_degree_lower_bound.log_two_mul_mul_nonneg E.H E.arithmetic_compatibility_of_three_comparisons hR
  have hsq : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions
