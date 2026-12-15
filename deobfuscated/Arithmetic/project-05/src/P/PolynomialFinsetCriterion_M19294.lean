module
public import P.PrimePolynomialRealBound_M01450

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

theorem polynomial_finset_criterion : prime_polynomial_bound_7 := by
  intro f S m
  simp [relation_endomorphism, Polynomial.eval_prod, Polynomial.eval_comp]

end w_arith.FinitePolynomialEstimates
