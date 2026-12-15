import P.AnalyticSimpleRootFamily_M21305
import P.NondegenerateEvaluationFrame_M91350
import P.ZeroFreePolydiscIffRingBifiltration_M86218
import P.HomogeneousGluingBaseChange_M28051

set_option autoImplicit false
namespace PolynomialMethods.PolynomialPresentation.box_parametrization_principle
open CoreConstructions
theorem finite_index_condition_of_filtration_breakpoints (o : PairedCoreHypotheses) (F : ℕ → ℕ) (ok : EffectiveMatrixTransfer F) (al : AdjointGeneratingTriple.square_corner_polynomial_condition F) (lv : FiltrationBreakpoints) : finite_index_condition_23 := finite_bound_of_filtration o (AnalyticPolynomial_2.exists_rescaled_parameter_bounds (finite_extension_differential_of_paired_core o))
  (MatrixSubspaceBounds.monomial_product_adds_weights (analytic_ball_condition_of_paired_core o) (analytic_matrix_condition_of_paired_core_1 o) (canonical_heights_of_paired_core_1 o))
  (MatrixSubspaceBounds.polynomial_estimate_of_nonneg (analytic_ball_condition_of_paired_core o) (analytic_simple_root_family o) (valued_polynomial_of_paired_core_1 o) PolynomialSpan_4.FiniteSpan.sym PolynomialSpan_4.polynomial_map_differential_condition.aev_100 PolynomialSpan_4.FiniteIntegralSums_1.exists_ratio_generators)
  (bounded_span_condition.fin (canonical_heights_of_paired_core_1 o) (box_approximation_of_paired_core_1 o) (approximation_of_paired_core o) (dehomogenization_coeff_of_paired_core o) (ArithmeticPolynomials_9.exists_bezout_on_zero_locus o) (exists_symplectic_shift_of_paired_core o)) F ok al lv
end PolynomialMethods.PolynomialPresentation.box_parametrization_principle
