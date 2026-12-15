module
public import P.PolynomialHeightBound_M37832

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1

open Polynomial w_arith.FinitePolynomialEstimates

namespace explicit_coefficient_threshold

theorem prime_polynomial_bound_cast (r A : ℕ) : prime_polynomial_real_bound_1 r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold prime_polynomial_real_bound_1
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem prime_polynomial_bound_pos {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < prime_polynomial_real_bound_1 r (A : ℝ) := by
  rw [prime_polynomial_bound_cast]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem prime_polynomial_bound_le_half {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : prime_polynomial_real_bound_1 r (A : ℝ) ≤ 1 / 2 := by
  rw [prime_polynomial_bound_cast]
  have h_loc_9582 : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have h_loc_20698 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast h_loc_9582
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end explicit_coefficient_threshold

open explicit_coefficient_threshold in
theorem coefficient_threshold_of_shift_bounds (hS : separable_shift_product) (h3 : exclude_three_shifted_values) (hW : finite_polynomial_family_condition_2) : explicit_coefficient_threshold := by
  intro f H A hsep hr hH hL X
  have hC := hW (indexed_integer_polynomial_condition f) (prime_polynomial_real_bound_1 f.natDegree (A : ℝ)) (2 * H + 2) (polynomial_height_bound_3 f.natDegree H A)
    (prime_polynomial_bound_pos hr A) (prime_polynomial_bound_le_half hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [prime_polynomial_bound_cast] at hC
  exact hC

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
