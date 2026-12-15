module
public import P.PrimeComplexSubring_M07643

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

def rational_weierstrass_curve : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def elliptic_prime_condition_3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → weierstrass_reduction_condition_at_nat rational_weierstrass_curve p

def prime_torsion_hypothesis : Prop := torsion_basis_product_formula → elliptic_prime_condition_3

end w_arith.Variants_1.is_surjective_mod_prime
