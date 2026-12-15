import P.PolynomialWitnessCondition_M55637

namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102

theorem prime_number_criterion : multivariate_polynomial_hypothesis_5 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
