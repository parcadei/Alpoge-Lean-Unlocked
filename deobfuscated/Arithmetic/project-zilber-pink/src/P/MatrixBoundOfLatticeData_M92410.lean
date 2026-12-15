import P.ExistsAnalyticInverseAdd_M88610
import P.MatrixBoundOfLatticeData_M79878

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem matrix_bound_of_lattice_data : coefficient_growth_of_conjugate_order :=
  L.matrix_bound_of_lattice_data (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) (complex_span_extension ⟨⟩) (tensor_lattice_of_paired_core ⟨⟩) number_field_polynomial_spec_2 number_field_of_system_bounds

end differentiable_function_integral_estimate.J
