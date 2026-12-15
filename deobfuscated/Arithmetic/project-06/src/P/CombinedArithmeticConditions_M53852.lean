module
public import P.ArithmeticDescentConditionHolds_M52833
public import P.ArithmeticWeierstrassCondition_M46476
public import P.FiniteDifferentialBound_M45533
public import P.DedekindFieldConditionHolds_M22354
public import P.PrimeCharacterTheorem_M63049
public import P.PrimeMatrixIdentity_M40713
public import P.HeckeGroupBound_M41024
public import P.NumberFieldPrimeCriterion_M89963
public import P.JHeightUpperBound_M46009
public import P.TripleIndicesEqHeckeRepresentatives_M38910
public import P.WeierstrassConditionHolds_M56077
public import P.ModularValuationEstimates_M29293
public import P.WeierstrassBoundOfAuxiliaryEstimates_M02442
public import P.LargePrimeHeightContradiction_M15040
public import P.NumberFieldBoundOfEtaleSolution_M47168
public import P.PrimeResidueBoundOfEstimates_M45236
public import P.WeierstrassBoundOfWittDiscriminant_M98431
public import P.PrimeResidueConditionHolds_M96998
public import P.FiniteSetRingCondition_M31931
public import P.PolynomialValuationPrinciple_M38218
public import P.ModularFunctionValuationCriterion_M31663
public import P.EmbeddingMemAlgebraicClosure_M63585
public import P.NumberFieldBoundOfSzpiro_M75605
public import P.WeierstrassReductionOfModularPolynomia_M94285
public import P.GaloisActionOnPointsInjective_M85906
public import P.CurveBoundOfSerreUniformity_M92839
public import P.SharpSzpiro_M10826
public import P.HeightOnePrimeProperty_M47420
public import P.WittDiscriminantOfBounds_M71768
public import P.ValuationConditionOfDedekind_M17096
public import P.ValuationPolynomialPropertyHolds_M60395
public import P.WeierstrassArithmeticOfSerreUniformity_M95224
public import P.PrimeCastNeZeroOfNe_M16851
public import P.ModularConditionsOfValuation_M62825
public import P.ExistsPeriodEndomorphism_M47382
public import P.SharpSzpiroConjectureHolds_M47446
public import P.ValuationPolynomialReduction_M53005
public import P.ModularValuationReduction_M96491

@[expose] public section

namespace Corollaries_1

theorem combined_arithmetic_conditions : modular_discriminant_surj_and_orbit_fibers ∧ valuation_bound_condition_7 ∧ torsion_coordinate_polynomial_valuation_condition ∧ modular_value_eq_discriminant ∧ polynomial_valuation_condition_10 ∧ torsion_coordinate_polynomial_valuation_condition_1 :=
  modular_valuation_estimates

theorem valuation_condition_holds : valuation_condition :=
  valuation_condition_of_dedekind dedekind_field_condition_holds

theorem prime_residue_properties : modular_torsion_transformation_law ∧ modular_torsion_coordinate_invariance ∧ torsion_coordinate_fourier_expansion ∧ torsion_fourier_coeff_galois_action ∧ modular_torsion_square_and_cube ∧
    torsion_separation_and_pair_fourier_expansions ∧ torsion_expansion_initial_coefficients :=
  modular_conditions_of_valuation valuation_condition_holds combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.2.2.1

theorem witt_discriminant : witt_discriminant_condition :=
  witt_discriminant_of_bounds prime_residue_condition_holds_17 prime_residue_properties.2.1 prime_residue_properties.2.2.1 prime_residue_properties.2.2.2.1
    prime_residue_properties.2.2.2.2.2.1 combined_arithmetic_conditions.2.2.2.1 prime_residue_properties.2.2.2.2.1 combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1
    finite_group_bound

theorem prime_residue_condition_17 : modular_lifting_condition_1 :=
  prime_residue_bound_of_estimates prime_residue_condition_holds_17 combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1 combined_arithmetic_conditions.2.2.2.2.2
    finite_differential_bound prime_matrix_identity real_logarithmic_bound
    hecke_group_bound combined_arithmetic_conditions.2.2.1

theorem dedekind_prime_estimate_1 : dedekind_prime_ideal_condition_2 := fun p _ t hp ht => by
  obtain ⟨N₀, m₀, c, F, h⟩ := witt_discriminant p t hp ht
  exact prime_residue_condition_17 p t N₀ m₀ c F hp ht h

theorem serre_uniformity_question_holds : serre_uniformity_question_1 :=
  weierstrass_condition_holds_1 sharp_szpiro_conjecture_holds_1

theorem number_field_bound_parameters : NumberFieldBoundParameters :=
  modular_function_valuation_criterion weierstrass_condition_of_lseries serre_uniformity_question_holds serre_uniformity
    sharp_szpiro_conjecture_holds_1 (weierstrass_arithmetic_of_serre_uniformity serre_uniformity_question_holds serre_uniformity)
    combined_arithmetic_conditions.2.2.2.2.1 valuation_condition_holds prime_residue_properties.2.1 prime_residue_properties.2.2.1
    prime_residue_properties.2.2.2.2.2.1 combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.2.2.1 dedekind_field_condition_holds_13

theorem valuation_condition_holds_1 : modular_coeff_expansion_prime_multiples :=
  valuation_condition_of_polynomial_bounds prime_residue_properties.2.1 prime_residue_properties.2.2.1 prime_residue_properties.2.2.2.1

theorem weierstrass_number_field_bound_5 : curve_relation_of_nonequivalence :=
  weierstrass_reduction_of_modular_polynomial integral_matrix_property_1 combined_arithmetic_conditions.2.2.2.1 weierstrass_condition_of_lseries
    sharp_szpiro_conjecture_holds_1 (curve_bound_of_serre_uniformity serre_uniformity)

theorem weierstrass_dedekind_condition_holds : weierstrass_relation_implication :=
  local_condition_of_sharp_szpiro weierstrass_condition_of_lseries sharp_szpiro_conjecture_holds_1

theorem weierstrass_height_estimate_1 : weierstrass_dedekind_condition :=
  valuation_polynomial_reduction number_field_bound_parameters height_one_prime_property prime_character_theorem
    serre_uniformity prime_residue_properties.2.1 prime_residue_properties.2.2.1 prime_residue_properties.2.2.2.1
    prime_residue_properties.2.2.2.2.1 prime_residue_properties.2.2.2.2.2.1 valuation_condition_holds valuation_polynomial_property_holds
    combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1 combined_arithmetic_conditions.2.2.2.1 prime_residue_properties.2.2.2.2.2.2 polynomial_valuation_principle_1
    dedekind_field_condition_holds number_field_condition_holds_2 dedekind_field_condition_holds_13
    arithmetic_descent_condition_holds modular_matrix_theorem dedekind_prime_estimate_1

theorem elliptic_field_bound : weierstrass_integrality_condition_1 :=
  modular_valuation_reduction number_field_bound_parameters height_one_prime_property prime_residue_properties.2.1
    prime_residue_properties.2.2.1 prime_residue_properties.2.2.2.1 prime_residue_properties.2.2.2.2.1 prime_residue_properties.2.2.2.2.2.1
    valuation_condition_holds valuation_polynomial_property_holds combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1 combined_arithmetic_conditions.2.2.2.1
    prime_residue_properties.2.2.2.2.2.2 polynomial_valuation_principle_1 dedekind_field_condition_holds
    number_field_condition_holds_2 dedekind_field_condition_holds_13 arithmetic_descent_condition_holds
    modular_matrix_theorem dedekind_prime_estimate_1

end Corollaries_1
