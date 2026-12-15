import P.ScaleDominates_M63191
import P.NormSqMulPowLeSumOfSquares_M17573
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations.LinearPresentation
open Matrix

theorem lie_normalizer_bound (bs : absolute_value_hypothesis) (sum_range_mul_projector : local_approximation_bound) (al : alg_of_size_of_invariant_siegel_quot) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : scale_valuation_extension_condition := fun D M M0 lie_word_functional_list t x => by
  obtain ⟨U, u, s, sp⟩ := analytic_matrix_data.MatrixNorms_1.norm_sq_mul_pow_le_sum_of_squares bs sum_range_mul_projector al coordinate_bound_of_growth lie_normalizer_reduction_1 D M M0 lie_word_functional_list
  have top := ((lie_normalizer_reduction_1 D ⊤ _).2 t).2.2 U _ u.1 fun y hy => s.ge hy.1
  refine Submodule.span_le.2 ?_ (sp x (top trivial))
  rintro _ ⟨γ, g, rfl⟩
  refine sub_mem (Submodule.subset_span ⟨γ, g, rfl⟩) (Submodule.subset_span ⟨1, one_mem (D.norm_kronecker_eq_mul M), ?_⟩)
  simp [inv_height_bound_iff_mul_mem]

end finite_scale_index.IntegralValuations.LinearPresentation
