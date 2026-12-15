module
public import P.WeierstrassBoundOfSerreUniformity_M23045
public import P.WeierstrassConditionOfPrimeBounds_M06078

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem modular_valuation_polynomial_transfer (hKr : modular_coeff_expansion_prime_multiples) (h_loc_22470 : polynomial_valuation_principle)
    (h_loc_6367 : arithmetic_descent_condition_2) (h_ne_zero_522 : number_field_bound_condition)
    (h_loc_7879 : finite_place_height_condition) (h_loc_8905 : valuation_condition) (polynomial_degree_bound_of_dimension_and_order : dedekind_domain_and_field_condition)
    (h_arg_7985 : number_field_condition) (h_loc_3615 : torsion_separation_and_pair_fourier_expansions) (h_loc_3778 : polynomial_evaluation_valuation_condition)
    (h_loc_6384 : modular_discriminant_surj_and_orbit_fibers) (h_loc_5865 : valuation_bound_condition_7) (h_loc_1625 : modular_value_eq_discriminant) (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion)
    (h_loc_13771 : torsion_fourier_coeff_galois_action) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_11712 : NumberFieldBoundParameters) (h_loc_22416 : elliptic_reduction_condition_3)
    (h_loc_7162 : modular_integrality_condition) (hD : dedekind_number_field_condition_1) (h_loc_17789 : torsion_basis_product_formula) : weierstrass_local_and_reduction_of_prime := by
  intro hL
  have hT : KroneckerReductionHypotheses := ⟨hKr, h_loc_22470, h_loc_6367, h_ne_zero_522, h_loc_7879, h_loc_8905, polynomial_degree_bound_of_dimension_and_order, h_arg_7985, h_loc_3615, h_loc_3778, h_loc_6384, h_loc_5865,
    h_loc_1625, h_mem_374, h_le_3977, h_loc_13771, analytic_compatibility_1⟩
  exact ⟨weierstrass_bound_of_serre_uniformity hT h_loc_11712 h_loc_22416 h_loc_7162 hD h_loc_17789 hL,
    weierstrass_condition_of_prime_bounds hT h_loc_11712 h_loc_22416 h_loc_7162 hL⟩

end Corollaries_1
