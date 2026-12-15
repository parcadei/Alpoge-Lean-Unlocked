import P.CompatibleLevelOperators_M65533
import P.FgAdjoinAndIsTranscendenceBasis_M94744

set_option autoImplicit false
namespace finite_scale_index.analytic_matrix_data.PolynomialIndexWitnesses

theorem polynomial_sum_range_bound (h : analytic_on_complex_ball.complex_intermediate_field_bound.exists_homogeneous_polynomial_presentation) : series_evaluation_algebra := fun D M k M0 lie_word_functional_list com_109 => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 lie_word_functional_list com_109
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end finite_scale_index.analytic_matrix_data.PolynomialIndexWitnesses
