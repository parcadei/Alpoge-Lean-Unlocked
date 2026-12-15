module
public import P.OnePointFactorNeZero_M36251
public import P.LocalSumAddBaseLeBound_M32287

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 MetricCone weighted_atlas_transform

namespace GradedCoefficientSystem
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PrimeIdealModel 𝔽 O M P 𝔓} {ι : O →+* prime_field_alg_closure P} {R : Fin_101.{0} (prime_field_alg_closure P)}
  (Z : GradedCoefficientSystem B ι R)

theorem neighborhood_le_coefficient_bound (c : FixedPairDecomposition M) (V : Finset (OnePoint (prime_field_alg_closure P))) (q : ℕ) :
    (Z.transcendental_parameter_1 c).coefficient_bound_of_algebraic_independence + ∑ x ∈ V, Z.valuation_neighborhood_condition c x q ≤ c.coefficient_bound_of_algebraic_independence := by
  have h1 := Z.local_sum_add_base_le_bound c V q
  have h2 := (Z.coefficient_bound_le_restrict c).2
  linarith

theorem transcendental_coefficient_bound_le (c : FixedPairDecomposition M) : (Z.transcendental_parameter_1 c).coefficient_bound_of_algebraic_independence ≤ c.coefficient_bound_of_algebraic_independence := by
  simpa using Z.neighborhood_le_coefficient_bound c ∅ 0

end GradedCoefficientSystem
end com_125.Field
