import P.WittCoordinateLift_M25747
import P.FiniteIndexSpanCondition_M63912
import P.MapAevalEqZeroOfKerLe_M21020
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
namespace finite_scale_index.BinaryPolynomial_1
variable (S : DerivationEmbeddingInvariance)

def core_extension_condition_2 : Prop := polynomial_relation_condition_18 → E.analytic_matrix_condition_17 → IntegralValuations_3.valuation_conditions_comap_iff → polynomial_family_property_1 → has_prescribed_valuation_exponents.integer_polynomial_root_and_separation_bounds → has_prescribed_valuation_exponents.field_extension_polynomial_condition → has_prescribed_valuation_exponents.complex_family_condition → has_prescribed_valuation_exponents.analytic_number_field_condition_1 → has_prescribed_valuation_exponents.even_theta_compatibility S → RankedValueSpace.even_theta_relations_condition S → even_theta_relations_condition S
def product_locus_dimension_of_prime_valuations : Prop := polynomial_valuation_condition_2 → derived_killing_and_compl_center → differential_locus_condition → polynomial_relation_condition_18 → valuation_conditions_comap_iff → analytic_matrix_condition_2 → prime_valuation_condition_2 → number_field_valuation_criterion → coefficient_family_field_extension_condition → fib_100.graded_fraction_analytic_growth_condition → MatrixReduction.even_theta_valuation_condition_2 S → indexed_polynomial_row.number_field_valuation_condition_65 S → galois_compatible_lift_condition S →
  prime_valuation_condition S → product_locus_dimension_bound_1 S
def core_comparison_condition_3 : Prop := polynomial_relation_condition_18 → E.analytic_matrix_condition_17 → IntegralValuations_3.valuation_conditions_comap_iff → E.padic_matrix_nonvanishing_on_coset → MatrixReduction.arithmetic_valuation_hypothesis_1 → indexed_polynomial_row.number_field_valuation_property S → E.subfield_descent_with_bounds S → E.analytic_number_field_condition_1 S → indexed_polynomial_row.valuation_subring_encard_bound S → analytic_matrix_condition_2 → prime_valuation_condition S →
  product_locus_dimension_bound_1 S → rational_box_arithmetic_condition S
def arithmetic_core_condition : Prop := valuation_conditions_comap_iff → analytic_matrix_condition_2 → prime_valuation_condition_2 → number_field_valuation_criterion → tagged_matrix_uniform_bound → fib_100.polynomial_analyticity_condition_1 → E.polynomial_bound_in_finrank_and_height S → galois_compatible_lift_condition S → product_locus_dimension_bound_1 S → rational_box_arithmetic_condition S → power_series_valuation_hypothesis S → differential_integrality_condition_2 S

theorem polynomial_submodule_criterion (w : polynomial_valuation_condition_2) (r : derived_killing_and_compl_center) (fx : differential_locus_condition) (eta_100 : polynomial_relation_condition_18) (pr : polynomial_derivative_condition_5) (lc : tagged_matrix_uniform_bound) (pl : valuation_conditions_comap_iff) (exists_injective_matrix_extension : analytic_matrix_condition_2) (re : prime_valuation_condition_2) (sp : number_field_valuation_criterion)
    (weierstrass_invariants_and_torsion_mem : coefficient_family_field_extension_condition) (local_condition_of_not_dvd : fib_100.polynomial_analyticity_condition_1) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (transform_polynomial_pair : galois_level_hom_compatibility) (t1 : polynomial_family_property_1) (en : Top.absolute_value_extension_condition) (s0 : fib_100.graded_fraction_analytic_growth_condition) (ch : E.analytic_matrix_condition_17) (closed_pair_orbit_bound : IntegralValuations_3.valuation_conditions_comap_iff)
    (exists_monic_division_degree_bound : E.padic_matrix_nonvanishing_on_coset) (definable_vector_combination : MatrixReduction.arithmetic_valuation_hypothesis_1) (tendsto_inv_pow_at_top_zero : even_theta_relations_condition S) (ht : MatrixReduction.even_theta_valuation_condition_2 S) (rk : indexed_polynomial_row.number_field_valuation_condition_65 S) (bounded_relation_complexity_of_section_coordinate : indexed_polynomial_row.number_field_valuation_property S) (m768693 : E.subfield_descent_with_bounds S)
    (go : E.analytic_number_field_condition_1 S) (ce : indexed_polynomial_row.valuation_subring_encard_bound S) (eval_sum_smul_basis : E.polynomial_bound_in_finrank_and_height S) (a : prime_valuation_of_polynomial_derivative S) (b : prime_valuation_of_even_theta S) (g : product_locus_dimension_of_prime_valuations S) (t : core_comparison_condition_3 S)
    (f : valuation_condition_of_tower_and_prime S) (c : local_number_field_bounds S) (l : arithmetic_core_condition S) (e : theta_system_admissibility_criterion S) : Top.even_theta_relation_condition_3 S :=
  have a := a w pr weierstrass_invariants_and_torsion_mem local_condition_of_not_dvd
  have b := b eta_100 exists_alg_equiv_of_fixed_values transform_polynomial_pair t1 local_condition_of_not_dvd en tendsto_inv_pow_at_top_zero
  have g := g w r fx eta_100 pl exists_injective_matrix_extension re sp weierstrass_invariants_and_torsion_mem s0 ht rk a b
  have t := t eta_100 ch closed_pair_orbit_bound exists_monic_division_degree_bound definable_vector_combination bounded_relation_complexity_of_section_coordinate m768693 go ce exists_injective_matrix_extension b g
  e exists_injective_matrix_extension eval_sum_smul_basis (c pl exists_injective_matrix_extension t) (l pl exists_injective_matrix_extension re sp lc local_condition_of_not_dvd eval_sum_smul_basis a g t (f w pl g t))

end finite_scale_index.BinaryPolynomial_1
