import P.FieldRangeLeOfRatiosGenerate_M75157
import P.ExistsIntegralAdjointSeparator_M51813
import P.PolynomialBoundOfRealEstimate_M85264
import P.ExistsNsmulMemLatticeSpan_M01299

set_option autoImplicit false
namespace ArithmeticAlgebra.J
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.point_direction_relation
theorem finite_indexed_family_property : level_change_dimension_condition := T.finite_indexed_family_property embedding_weight_hypotheses lie_height_hypotheses_hold (modular_of_matrix_condition ⟨⟩) (B.eval_sum_elim_eq_algebra_map_mul embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix ⟨⟩))
theorem polynomial_bound_of_real_estimate : exists_monotone_family_parameter := BoundedPolynomialData.polynomial_bound_of_real_estimate embedding_weight_hypotheses lie_height_hypotheses_hold (polynomial_condition_of_modular_matrix ⟨⟩) (analytic_condition_of_modular_matrix ⟨⟩) (analytic_polynomial_of_subgroup ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) (height_bound_of_subgroup_domain ⟨⟩) (finite_submodule_of_subgroup_domain ⟨⟩) (intermediate_field_polynomial_of_domain ⟨⟩) (field_valuation_of_subgroup_domain ⟨⟩) (real_bound_of_subgroup_domain ⟨⟩) PolynomialMethods.K.box_parametrization_principle.norm_pairing_le_of_orthogonal
theorem exists_nsmul_mem_lattice_span : paired_representation_bounds_empty := IsSaturated_1.exists_nsmul_mem_lattice_span embedding_weight_hypotheses (polynomial_condition_of_modular_matrix ⟨⟩) lie_height_hypotheses_hold.base (modular_of_matrix_condition ⟨⟩) (analytic_matrix_of_subgroup ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) (finite_submodule_of_subgroup_domain ⟨⟩) (height_bound_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup_domain ⟨⟩) (even_theta_of_subgroup ⟨⟩) (finite_matrix_of_subgroup_domain ⟨⟩) (field_polynomial_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup_domain_1 ⟨⟩) (degree_of_subgroup_domain ⟨⟩) (degree_condition_of_subgroup ⟨⟩) (height_of_subgroup_domain ⟨⟩)
theorem exists_uniform_eventual_bound : (∃ S, is_admissible_theta_system S) → zilber_pink_height_condition_2 := valuation_descent_of_reduction finite_indexed_family_property exists_nsmul_mem_lattice_span polynomial_bound_of_real_estimate
end ArithmeticAlgebra.J
