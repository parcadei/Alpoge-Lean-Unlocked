import P.ModularOfMatrixCondition_M02396
import P.HeightEstimateOfAnalyticFibers_M29688
import P.ValuationExtensionOfHeight_M05051

set_option autoImplicit false
namespace ArithmeticMatrix.point_direction_relation
open finite_scale_index
theorem height_estimate_of_analytic_fibers (h : ∃ S, is_admissible_theta_system S) : matrix_differential_hypothesis_1 ∧ pullback_matrix_submodule_condition ∧ intermediate_polynomial_condition_3 ∧ matrix_submodule_condition_10 := ⟨intermediate_field_of_atlas h, h.elim fun S e =>
  C.height_estimate_of_analytic_fibers embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1 (polynomial_condition_of_modular_matrix ⟨⟩) (analytic_condition_of_modular_matrix ⟨⟩) (modular_of_matrix_condition ⟨⟩) (analytic_of_subgroup_domain ⟨⟩) (analytic_polynomial_condition_of_subgroup_domain ⟨⟩) (analytic_polynomial_of_subgroup ⟨⟩) (filtration_integrable_of_subgroup ⟨⟩) (log_bound_of_subgroup_domain ⟨⟩) (height_of_subgroup_domain ⟨⟩) (polynomial_condition_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup ⟨⟩) (intermediate_field_criterion_of_subgroup_domain ⟨⟩) (height_bound_of_subgroup_domain ⟨⟩) (analytic_matrix_of_subgroup_domain ⟨⟩) (even_theta_of_subgroup ⟨⟩) (finite_matrix_of_subgroup_domain ⟨⟩) (field_polynomial_of_subgroup_domain ⟨⟩) (degree_of_subgroup_domain ⟨⟩) (degree_condition_of_subgroup ⟨⟩)
    S (algebra_condition_of_subgroup_domain ⟨⟩ S) (intermediate_field_of_admissible_theta_1 ⟨⟩ S e) (intermediate_field_of_atlas h)⟩
theorem cases : matrix_differential_to_finite_scale_index ∧ matrix_analytic_at.simultaneous_projective_realization ∧ height_bounds_of_matrix_differential := ⟨complex_matrix_condition_of_subgroup ⟨⟩, matrix_analytic_at.valuation_extension_of_height embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1, matrix_analytic_at.complex_matrix_of_lie_height embedding_weight_hypotheses lie_height_hypotheses_hold core_data_1⟩
end ArithmeticMatrix.point_direction_relation
