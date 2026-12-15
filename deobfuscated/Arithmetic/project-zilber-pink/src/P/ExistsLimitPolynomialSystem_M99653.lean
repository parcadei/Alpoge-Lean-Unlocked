import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.ExistsKernelVectorOrBoundedMultiplier_M83286
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
namespace ArithmeticMatrix.matrix_analytic_at.bounded_transcendence_basis_and_generators
theorem exists_limit_polynomial_system (a : EmbeddingWeightHypotheses) (y : FiberAnalyticHypotheses) : bounded_rational_parameter_existence := fun g r 𝔲 s =>
  let ⟨n, D, ρ, h1, h2, h3, h4, h5, abv_100⟩ := exists_uniform_homogeneous_coordinates a.l.scalar_field_condition a.l.module_condition_1 y.span_products_eq_prod_span g r 𝔲
  ⟨n, D, ρ, h1, h2, h3, h4, h5, s, abv_100⟩
end ArithmeticMatrix.matrix_analytic_at.bounded_transcendence_basis_and_generators
