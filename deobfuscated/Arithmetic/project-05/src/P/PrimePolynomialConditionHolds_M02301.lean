module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

theorem prime_polynomial_condition_holds_1 : prime_polynomial_condition_1 := by
  rintro k n ⟨hn, h_loc_12449⟩
  calc naturalRadical_1 n ^ k = ∏ p ∈ n.primeFactors, p ^ k := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right hp'.pos <|
        (hp'.pow_dvd_iff_le_factorization hn.ne').1 (h_loc_12449 p hp' (Nat.dvd_of_mem_primeFactors hp))
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

end Corollaries_1
