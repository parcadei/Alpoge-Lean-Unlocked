import P.ExistsAnalyticInverseAdd_M88610
import P.AdmissibleFormsCriterion_M21642

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem hb (e : finite_polynomial_family_for_frames) : differential_data_point_height_bound :=
  rational_matrix_bound.admissible_forms_criterion (nondegenerate_matrix_conditions_of_core ⟨⟩) (dependence_and_separation_of_paired_core ⟨⟩) (analytic_condition_of_paired_core_1 ⟨⟩) (complex_real_of_core ⟨⟩) (admissible_forms_of_paired_core ⟨⟩) (analytic_finiteness_of_paired_core ⟨⟩)
    (group_field_of_paired_core ⟨⟩) (continuous_group_of_paired_core ⟨⟩) (admissible_mod_of_core ⟨⟩) (matrix_vector_submodule_of_paired_core ⟨⟩) (admissible_weight_of_core ⟨⟩) (tensor_lattice_of_paired_core ⟨⟩)
    number_field_polynomial_spec_2 trace_matrix_mul_vec_eq_zero.good e valuation_refinement_polynomial_bound arithmetic_polynomial_of_analytic_data exi_104

end differentiable_function_integral_estimate.J
