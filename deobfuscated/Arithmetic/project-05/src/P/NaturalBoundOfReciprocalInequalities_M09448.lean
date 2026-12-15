import P.EtaleSolutionOfDegreeStep_M15099
import P.OneLeOfNaturalInequality_M13658
import P.NaturalExponentialBound_M33127
import P.SuccPowLe_M33959
import P.RadicalSqLeOfSmallSimplePrimes_M41851

namespace w_arith.NatBounds.Preliminaries

open AbcStatement_1 Corollaries_1.PrimeExponentialSum

theorem natural_bound_of_reciprocal_inequalities {K : ℕ → ℕ} (hK : ∀ n : ℕ, NaturalInequalityAt_1 (1 / ((n : ℝ) + 1)) (K n)) : polynomial_prime_bound_condition_1 K :=
  natural_estimate_of_reciprocal_inequalities natural_exponential_bound natural_prime_condition_2 finite_prime_polynomial_bound_1 hK

theorem explicit_integer_constant_property : polynomial_prime_bound_condition_1 ExplicitConstantsForm_1.integerConstant_1 :=
  natural_bound_of_reciprocal_inequalities ExplicitConstantsForm_1.natural_inequality_at_reciprocal

end w_arith.NatBounds.Preliminaries
