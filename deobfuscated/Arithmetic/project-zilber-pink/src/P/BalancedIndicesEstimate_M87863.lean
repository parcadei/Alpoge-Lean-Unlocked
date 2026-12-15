import P.RelationClosureSubset_M75322
import P.EvalWeightedHomogeneousScale_M06784

set_option autoImplicit false
namespace is_admissible_matrix.C

theorem bal_100 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix) (good : analytic_number_field_condition_1) (combine_algebra_blocks : admissible_weight) (exists_alg_equiv_of_fixed_values : invariant_valuation_matrix_submodule_condition) (gc : conjugate_lift_and_filtered_expansion) :
    complex_function_growth_condition ∧ algebraic_ratio_approximation ∧ intermediate_field_matrix_condition_8 ∧ uniform_valuative_condition ∧ matrix_submodule_hypothesis ∧ polynomial_atlas_analytic_regularity ∧ valuation_family_scalar_condition ∧ integral_matrix_spec_and_dimension_formula ∧ paired_principal_open_realization :=
  have total_degree_aeval_le_sq := analytic_growth_of_polynomial_condition G l k evr_100 combine_algebra_blocks exists_alg_equiv_of_fixed_values gc
  have uniform_bounds_of_certificates := polynomial_bound_of_approximation_1 G l k evr_100 combine_algebra_blocks total_degree_aeval_le_sq
  have cl := integral_mvpoly_mem_range G l k evr_100 combine_algebra_blocks total_degree_aeval_le_sq uniform_bounds_of_certificates
  have period_lattice_transform := valuation_family_of_analytic_certificates G l k evr_100 combine_algebra_blocks uniform_bounds_of_certificates
  ⟨total_degree_aeval_le_sq, uniform_bounds_of_certificates, cl, homogeneous_orbit_approximation_bound G l combine_algebra_blocks cl, matrix_submodule_of_admissible_weight G l evr_100 good combine_algebra_blocks cl, analytic_regularity_of_matrix_identities l evr_100 combine_algebra_blocks, period_lattice_transform,
    modular_condition_of_valuation_family G l evr_100 good combine_algebra_blocks exists_alg_equiv_of_fixed_values gc uniform_bounds_of_certificates cl period_lattice_transform, polynomial_condition_of_field_matrix G l evr_100 good combine_algebra_blocks gc cl⟩

end is_admissible_matrix.C
