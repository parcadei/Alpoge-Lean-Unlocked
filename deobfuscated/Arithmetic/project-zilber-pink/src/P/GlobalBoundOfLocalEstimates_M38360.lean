import P.ExistsBoundedRationalWitness_M32625
import P.InvariantSiegelFamily_M34855

set_option autoImplicit false
namespace PolynomialMethods_1
open finite_scale_index

def paired_arithmetic_condition : Prop := ∀ S, is_admissible_theta_system S → weighted_degree_sequence_condition S
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ _ : ∀ S, is_admissible_theta_system S, matrix_differential_hypothesis_1
theorem global_bound_of_local_estimates (ht : H.weighted_degree_of_theta_and_valuation_data) (sz : ∀ S, H.even_theta_relations_valuation_condition S) (inv_product_pos_and_le_inv_mul_pow : H.theta_valuation_of_admissible_system) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (exists_integral_tuple_nonvanishing : SiegelGeometry.weighted_degree_sequence_condition.number_field_valuation_property) (cls : H.polynomial_method_condition) (s1 : H.coordinate_neighborhood true)
    (s2 : H.coordinate_neighborhood false) (operator_relations_of_anticommutation : H.graded_family_valuation_of_even_theta_relations) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (first_factor_relation_of_product : polynomial_family_property_1) (cont_diff_at_smul_fderiv_apply : ∀ S, H.even_theta_root_of_unity_witnesses S) : paired_arithmetic_condition :=
  lie_matrix_subgroup.analytic_estimate_of_local_bounds ht sz inv_product_pos_and_le_inv_mul_pow count_le_succ_height_mul_pi exists_integral_tuple_nonvanishing cls s1 s2 operator_relations_of_anticommutation exists_alg_equiv_of_fixed_values first_factor_relation_of_product cont_diff_at_smul_fderiv_apply
theorem affine_height_le_of_pullback_vanishes (g : ValuationGrowthHypotheses) (s : valuative_matrix_condition_2) (h : paired_arithmetic_condition) : adjoint_mem_and_neg_eigenvalue := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end PolynomialMethods_1
