import P.WeightedIrreducibilityBounds_M55824
import P.HypersurfacePolynomialBound_M28192

set_option autoImplicit false
namespace ArithmeticAlgebra.ModularPolynomial
theorem factorial_cardinality_bound (a : ArithmeticMatrix.EmbeddingWeightHypotheses) : analytic_parameter_condition_3 := fun _ _ _ => is_admissible_matrix.B.BlockMatrixModel.exists_bounded_laurent_representatives
  ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.G.f.siegel_integral_data, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20, a.b.integral_polynomial_condition_33, a.b.hB1, a.b.admissible_rational_data⟩
theorem field_condition_of_graded_generators (a : ArithmeticMatrix.EmbeddingWeightHypotheses) (x : ArithmeticMatrix.LieHeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (go : is_admissible_matrix.arithmetic_level_condition 9) (F : ℕ → ℕ) (f : PolynomialMethods.GradedFractionGenerators F) : exists_level_subgroup_with_monomial_index F :=
  number_field_bound_of_graded_generators a x arithmetic_valuation_condition_holds go (factorial_cardinality_bound a) F f
end ArithmeticAlgebra.ModularPolynomial
