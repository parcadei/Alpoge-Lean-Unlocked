module
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

namespace w_arith.FinitePolynomialEstimates
open Polynomial

theorem polynomial_prime_result : prime_polynomial_estimate_2 := by
  intro g a
  unfold Corollaries_1.differential_exactness
  simp only [one_pow, mul_one]
  rw [eval_eq_sum_range]

end w_arith.FinitePolynomialEstimates
