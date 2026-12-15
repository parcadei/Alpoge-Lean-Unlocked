module
public import P.TorsionMatrixEntriesNeZero_M90347
public import P.PrimeCongruenceResult_M74547
public import P.PrimeCharacterConditionHolds_M52601
public import P.ResidueVectorNeZero_M40512
public import P.ExistsSmulEqOfCrossProductZero_M91333
public import P.PrimeModulusIndependence_M01414
public import P.NegMemSpecialLinearFiber_M87755
public import P.ModularResidueProperty_M42631
public import P.TwoNeZeroModOddPrime_M35450

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

theorem modular_condition_of_weierstrass (h : dedekind_weierstrass_condition) : prime_residue_matrix_condition_2 :=
  residue_field_property prime_character_condition_holds
    (prime_modulus_independence prime_congruence_property_1 matrix_prime_modulus_property)
    (prime_residue_estimate_holds_1 prime_congruence_result) (modular_residue_property h)

theorem dedekind_weierstrass_property_2 : modular_period_condition :=
  fun h => prime_condition_of_modular_condition (modular_condition_of_weierstrass h)

end w_arith.Variants_1.is_surjective_mod_prime
