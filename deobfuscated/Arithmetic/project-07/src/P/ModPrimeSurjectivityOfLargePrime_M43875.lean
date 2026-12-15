module
public import P.WeierstrassBoundOfParameterCondition_M78369
public import P.ModularValuationPolynomialTransfer_M55401
public import P.NumberFieldBoundOfEtaleSolution_M47168
public import P.LargePrimeHeightContradiction_M15040

@[expose] public section

namespace Corollaries_1

open AbcStatement_1

theorem elliptic_bounds : local_weierstrass_condition_4 ∧ weierstrass_prime_fourth_root_bound :=
  modular_valuation_polynomial_transfer valuation_condition_holds_1 polynomial_valuation_principle_1 arithmetic_descent_condition_holds
    modular_matrix_theorem prime_polynomial_estimate_16 valuation_condition_holds
    dedekind_field_condition_holds_13 number_field_condition_holds_2 prime_residue_properties.2.2.2.2.2.1
    valuation_polynomial_property_holds combined_arithmetic_conditions.1 combined_arithmetic_conditions.2.1 combined_arithmetic_conditions.2.2.2.1 prime_residue_properties.2.1
    prime_residue_properties.2.2.1 prime_residue_properties.2.2.2.1 prime_residue_properties.2.2.2.2.1 number_field_bound_parameters
    height_one_prime_property number_field_prime_criterion_2 prime_character_theorem serre_uniformity
    dedekind_prime_estimate_1

theorem comparison_bound_condition_holds : dedekind_prime_ideal_condition_2 :=
  dedekind_prime_estimate_1

theorem number_field_curve_estimate : local_weierstrass_condition_4 :=
  elliptic_bounds.1

theorem number_field_curve_auxiliary_bound : weierstrass_prime_fourth_root_bound :=
  elliptic_bounds.2

theorem mod_prime_surjectivity_of_large_prime : mod_prime_surjectivity_of_large_prime_1 :=
  dedekind_weierstrass_principle (prime_bound_of_field_condition_1 j_height_upper_bound)
    weierstrass_height_estimate_1 number_field_curve_estimate

theorem weierstrass_field_estimate_1 : uniform_weierstrass_height_condition :=
  core_condition_holds_3 mod_prime_surjectivity_of_large_prime number_field_curve_auxiliary_bound
    elliptic_field_bound (prime_bound_of_field_condition number_field_bound_5)
    weierstrass_number_field_bound_5 weierstrass_dedekind_condition_holds

theorem weierstrass_bounds_of_etale_solutions : torsion_condition_of_mod_prime_surjectivity → ∀ A : ℕ → ℕ, (∀ d, EtaleSolution d (1 / 100) (A d)) →
    curve_bound_condition (rounded_weierstrass_bound A) ∧ uniform_level_bound_2 (rounded_weierstrass_bound A 1 1) :=
  number_field_curve_reduction mod_prime_surjectivity_of_large_prime

end Corollaries_1
