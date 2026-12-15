import P.ExistsMarkedCurveFamily_M97239
import P.UniformPointsOverFiniteFields_M47597

namespace w_arith.ValuedPolynomialExtensions

theorem encard_bounded_polynomial_pairs_le : WeightedSequenceRelations fun n => 2 ^ 2 ^ (n + 12) := fun n k K _ _ _ _ z D a b c d μ T e f =>
  (ValuedFieldPolynomials_2.uniform_points_descends_to_subfield : UniformPoints_1.ValuedFieldPolynomials_2.WeightedSequenceRelations) n k K z D a b c d μ T e f _ le_rfl

theorem projective_valuation_criterion : projective_valuation_matrix_condition := (arithmetic_growth_of_auxiliary_bounds encard_bounded_polynomial_pairs_le).1

theorem exi_118 : dyadic_derivation_condition := (arithmetic_growth_of_auxiliary_bounds encard_bounded_polynomial_pairs_le).2.1

theorem hyperbolic_of_observable_filtration : Hyperbolic_1 := (arithmetic_growth_of_auxiliary_bounds encard_bounded_polynomial_pairs_le).2.2

end w_arith.ValuedPolynomialExtensions
