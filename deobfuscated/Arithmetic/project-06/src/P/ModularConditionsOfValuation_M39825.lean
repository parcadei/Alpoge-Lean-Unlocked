module
public import P.PrimePowerFiberScaling_M78551
public import P.ValuationConditionOfModularPolynomial_M32904
public import P.ModularTorsionValueSmul_M53456
public import P.HasSeriesCongr_M84480
public import P.MemMapRangeIffCoeffMem_M35151
public import P.PrimeModularProperty_M07322

@[expose] public section

namespace Corollaries_1.IterateUpperBound

theorem modular_conditions_of_valuation (hS : valuation_condition) (blo_104 : modular_discriminant_surj_and_orbit_fibers) (hL : modular_value_eq_discriminant) :
    modular_torsion_transformation_law ∧ modular_torsion_coordinate_invariance ∧ torsion_coordinate_fourier_expansion ∧ torsion_fourier_coeff_galois_action ∧ modular_torsion_square_and_cube ∧
      torsion_separation_and_pair_fourier_expansions ∧ torsion_expansion_initial_coefficients :=
  ⟨multivariate_valuation_condition_holds, modular_valuation_condition_holds_1, valuation_condition_holds_3, polynomial_valuation_condition_holds_1, valuation_condition_of_modular_polynomial hL,
    modular_function_of_valuation hS blo_104, prime_modular_property_1⟩

end Corollaries_1.IterateUpperBound
