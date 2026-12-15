import P.MRingComplexityFiltration_M25505
import P.ScaledMulMemFiltration_M53700

set_option autoImplicit false
namespace finite_scale_index.cross_ratios_in_subfield.C

theorem exists_multiple_of_eigenvalue_mem (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) : polynomial_method_condition := exists_finite_lie_representatives pow_100 exists_square_decomposition_of_quartic mul_vec_eq_zero_of_det_ne_zero det_102

theorem level_presentation_criterion : polynomial_coefficient_condition_5 := fun ℓ _ D g a => by
  obtain ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, h5, abv_100⟩ := exists_rational_presentation ℓ D.mem g a.1 a.2
  exact ⟨L', J, h, e, A, A', α, h1, h2, h3, h4, fun i k => (h5 i k).trans_eq (by simp), fun i k => (abv_100 i k).trans_eq (by simp)⟩

end finite_scale_index.cross_ratios_in_subfield.C
