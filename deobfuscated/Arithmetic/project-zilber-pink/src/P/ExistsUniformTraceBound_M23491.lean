import P.ExistsAnalyticInverseAdd_M88610
import P.OrderedIsoMulInv_M34420
import P.ExistsRightInverseMinorBound_M72383

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem exi_114 (h : bounded_equivariant_filtration_presentation) : polynomial_height_hypothesis_1 := S.exists_matrix_entry_bound_of_trace_le (complex_matrix_identities ⟨⟩) (matrix_vector_submodule_of_paired_core ⟨⟩) (admissible_weight_of_core ⟨⟩) number_field_polynomial_spec_2 h

theorem size (g M r : ℕ) (𝔲 : is_admissible_matrix.Sub r) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (R : ℕ) (l : Ari_100 9 g M) (f : rep_top_eq_smul g r M R) :
    D.BoundedCoefficientFamily (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) (PolynomialMatrix_4.E 9 R) :=
  is_admissible_matrix.period_coordinate_list.bounded_coefficients_det_transform (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) D (f.exi_138 l).1 (f.exi_138 l).2.1 (f.exi_138 l).2.2.1

end differentiable_function_integral_estimate.J
