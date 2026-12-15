module
public import P.PrimeBound_M29757

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem radical_estimate : polynomial_prime_density_condition_2 := fun m => by
  simp only [naturalRadical_1, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors,
    Nat.factors_eq, Nat.primeFactors]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end Corollaries_1
