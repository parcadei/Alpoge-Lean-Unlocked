import P.GradedFractionGenerators_M58596

set_option autoImplicit false
namespace PolynomialMethods_1
open finite_scale_index

def universal_even_theta_condition : Prop := ∀ S, even_theta_relations_condition_4 S
def ValuationGrowthHypotheses : Prop := (∃ S, is_admissible_theta_system S ∧ weighted_degree_sequence_condition S) → matrix_differential_hypothesis_1
theorem height_bound_of_valuation_reduction (h : fib_100.analytic_vanishing_condition) (a : valuation_reduction_principle) (b : unlikely_intersection_height_bound) (c : F.CanonicalHeights_1) (d : F.continuous_polynomial_condition_36) (e : fib_100.integer_exponent_data) (f : fib_100.graded_fraction_polynomial_condition) (t1 : fib_100.adjoint_mem_and_neg_eigenvalue) (t2 : fib_100.adjoint_translation_formula)
    (matrix_submodule_bound_combined : fib_100.AdjointGeneratingTriple) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (valuation_of_lie_reduction_1 : fib_100.finite_prime_condition) (polynomial_criterion_of_valuation_reduction : fib_100.prime_local_pairing_lower_bounds) : universal_even_theta_condition := h a b c d e f t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction
theorem valuation_growth_of_auxiliary_bounds (t : SiegelGeometry.F.zilber_pink_height_condition) (spec : special_locus_height_condition) (mem_of_iterate_smul_relation : theta_locus_cardinality_criterion) (st : subfield_descent) (lt : universal_even_theta_condition) (complex_of_rooted_direction_system : theta_field_of_admissible_even_system) : ValuationGrowthHypotheses := fun h =>
  top (fun S => is_admissible_theta_system S ∧ weighted_degree_sequence_condition S) t h spec mem_of_iterate_smul_relation st (fun _ w => w.1) (fun _ w _ => w.2) lt complex_of_rooted_direction_system
structure FiniteScaleCriteria : Prop where
  given : ValuationGrowthHypotheses
  conj : finite_scale_index.unlikely_intersection_height_bound_3
  fn : finite_scale_index.galois_level_hom_compatibility
  eq_of_coefficient_map_eq : finite_scale_index.coefficient_family_field_extension_condition
  exists_ring_model_of_product_independence : finite_scale_index.polynomial_family_property_1
  analytic_polynomial_of_weight_filtration : finite_scale_index.fib_100.polynomial_approximation_condition
  leaf : finite_scale_index.fib_100.matrix_extension_hypothesis

end PolynomialMethods_1
