module
public import P.ModularResidueValue_M31420
public import P.ModularResidueProperty_M42631
public import P.TwoNeZeroModOddPrime_M35450
public import P.TorsionMatrixEntriesNeZero_M90347
public import P.PrimeModulusIndependence_M01414
public import P.ExistsSmulEqOfCrossProductZero_M91333
public import P.ResidueVectorNeZero_M40512
public import P.PrimeCongruenceResult_M74547
public import P.PrimeCharacterConditionHolds_M52601
public import P.NegMemSpecialLinearFiber_M87755

@[expose] public section

namespace Corollaries_1

open w_arith.Variants_1.is_surjective_mod_prime

theorem dedekind_curve_criterion_1 : modular_period_condition := fun h_arg_4934 =>
  prime_condition_of_modular_condition <| residue_field_property prime_character_condition_holds
    (prime_modulus_independence prime_congruence_property_1 matrix_prime_modulus_property)
    (prime_residue_estimate_holds_1 prime_congruence_result) (modular_residue_property h_arg_4934)

end Corollaries_1
