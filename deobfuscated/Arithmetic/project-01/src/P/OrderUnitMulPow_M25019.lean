module

public import P.AbsoluteValueConditionZero_M41261

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial

namespace absolute_polynomial_estimate

variable {L : Type} [Field L]

theorem order_unit_mul_pow {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end absolute_polynomial_estimate

open absolute_polynomial_estimate in
theorem absolute_polynomial_bound_1 : absolute_polynomial_estimate := by
  intro L _ P y hP hunit scaled_root_bound hy
  by_contra h0
  set m := y.order.toNat
  have h_loc_22616 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [h_loc_22616, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have h_loc_11524 : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := order_unit_mul_pow (h_loc_11524 k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) h_loc_22616 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk eva_108
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm eva_108)
      apply PowerSeries.coeff_of_lt_order
      rw [order_unit_mul_pow (h_loc_11524 k hk) h_loc_22616 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [scaled_root_bound, map_zero] at key
  exact key rfl

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
