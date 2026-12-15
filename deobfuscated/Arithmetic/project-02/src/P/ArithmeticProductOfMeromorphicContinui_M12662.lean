import P.ModelLiftingPrinciples_M45104
import P.ContainsSpecialLinear_M35730

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility

theorem PolynomialSpecialization_7.arithmetic_product_of_meromorphic_continuity (s : ArithmeticProducts.ModelLiftingPrinciples) (e : ConePolynomialSystem.ArithmeticProductHypotheses) (b : Genus_1.projective_image_absolute_value_bound_condition) (p : ResidueMetricCompatibility) : PolynomialSpecialization_7.ArithmeticProductHypotheses :=
  ⟨e.bounded_height_interpolation, e.field_differential_condition, e.finite_coordinate_condition_8, e.differential_condition_2,
    s.differential_field_condition_7 e.bounded_height_interpolation e.field_differential_condition e.finite_coordinate_condition_8 e.differential_condition_2 e.lattice (s.leading e.finite_coordinate_condition_8 e.differential_condition_2),
    e.differential_extension_1, s.unit_action, e.intermediate_field_differential_condition, s.intermediate_field_differential_condition_2 e.field_differential_condition e.differential_condition_2 e.intermediate_field_differential_condition, s.avoid,
    s.differential_condition_1 e.bounded_height_interpolation e.field_differential_condition e.finite_coordinate_condition_8 s.avoid s.degenerate,
    s.filtered_independent_frame e.bounded_height_interpolation e.field_differential_condition e.differential_condition_2 e.intermediate_field_differential_condition s.submodule_condition_1
      (s.frames e.bounded_height_interpolation e.field_differential_condition e.finite_coordinate_condition_8 e.differential_condition_2 e.intermediate_field_differential_condition_6 e.family), b, p⟩

theorem Pol_100.arithmetic_product_of_meromorphic_continuity (s : ConePolynomialSystem.ModelLiftingPrinciples) (l : EquivariantRadialContraction) (x : GermEmbedding) (e : ConePolynomialSystem.ArithmeticProductHypotheses) (b : Genus_1.projective_image_absolute_value_bound_condition)
    (p : ResidueMetricCompatibility) : Pol_100.ArithmeticProductHypotheses := by
  have form := s.structural_condition_14 e
  have dual := s.dual_intermediate_field_bound e (s.analytic_regularity_9 e)
  have finite := s.analytic_differential_condition_49 l e dual (s.finrank_span_aeval_le e)
  exact ⟨e, form, s.regularity_condition_1 l e form dual finite (s.intermediate_field_valuation_spec l e), s.analytic_differential_condition_90 l e form dual, s.number_field_polynomial_condition_220 e form,
    s.analytic_derivative_condition_15 l (s.differential_compatibility_1 l x) (s.analytic_regularity_6 l) (s.analytic_bound_2 l (s.tensor l)), s.positive l,
    s.coordinate_frame_of_jacobian_ne_zero l e form dual (s.analytic_regularity_6 l) (s.adjoin_basis l e form finite) (s.derivative_bound l), b, p⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
