import P.PolynomialBoundOfHomogeneousHeight_M90515
import P.PolynomialSumRangeBound_M78788
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open SiegelGeometry Matrix MvPolynomial differentiable_function_integral_estimate differentiable_function_integral_estimate.subfield_descent
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_ring_maps_with_nilpotent_images Le exp_iterate_add bound_mono_right exp_bound_mono le_expansion exists_alg_hom_of_relations valuation_comparison_of_relations)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_and_dedekind_conditions_of_lifting (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (go : square_corner_number_field_polynomial_condition) (al : indexed_infinite_place_condition 6) (mu' : exists_analytic_bounds_of_symmetric_subspace 6)
    (z : square_corner_polynomial_hypothesis_1) : subgroup_growth_of_domain_height_bound ∧ orbit_height_of_height_degree_bound :=
  have sp : special_locus_height_condition := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨polynomial_bound_of_homogeneous_height G l k b symplectic_comparison_of_auxiliary_bounds go sp z, polynomial_condition_of_valuation_growth G l k b symplectic_comparison_of_auxiliary_bounds go sp mu' z⟩
end is_admissible_matrix.subfield_descent
