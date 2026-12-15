import P.ExistsBoundedReductionOfLocalBounds_M42699
import P.ExistsUniformResidueBound_M15278

namespace SmoothHypersurfaces_1.centralizes_rational_vector
theorem matrix_filter_of_search_bounds : bounded_reduction_derivative_condition → SearchEncodingBounds → multilinear_bounds_and_analyticity → derivative_bound_condition := fun eigenvalue_valuation_eq_of_integral_left_mul sl scaled_det_eq_of_mem_span _ _ r _ h _ _ _ _ _ _ _ _ =>
  coordinate_algebra_analytic_independence.continuous_at_gram_of_coordinates sl scaled_det_eq_of_mem_span (fun Y i j => PiLp.norm_apply_le (exi_110 Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (eigenvalue_valuation_eq_of_integral_left_mul r).2 Y Z; ⟨a, b, c, d⟩) h
end SmoothHypersurfaces_1.centralizes_rational_vector
