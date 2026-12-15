import P.SumMulMapSubSum_M53372
import P.PairingConditionOfAbsDetLe_M29655
import P.AdjointConjugateBracketCoordinates_M72079
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
namespace ArithmeticMatrix.PolynomialSubstitution_15
theorem den (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) : intermediate_field_polynomial_condition_5 := fun _ _ _ h₀ _ _ _ _ e =>
  subring_contains_differential_values e a.l.scalar_field_condition a.l.group_field_condition a.l.continuous_group_condition a.l.analytic_matrix_condition_20 a.G.f.coefficient_norm_1 a.G.f.matrix_nondegenerate x.hc x.canonical_height_criterion weighted_projectors_mul_inverse h₀
theorem valuation_condition_of_heights (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) : intermediate_field_valuation_condition_20 := fun _ _ _ h₀ _ _ _ _ e _ h =>
  ⟨fun _ _ => exists_invertible_basis_change weighted_projectors_mul_inverse h₀, exists_lifted_field_basis_1 e weighted_projectors_mul_inverse h₀ a.l.analytic_matrix_condition_20 x.hc x.canonical_height_criterion h⟩
theorem imaginary_coordinates_transform (a : EmbeddingWeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) : polynomial_relation_condition_15 := fun _ _ _ h₀ _ _ _ _ e => exists_real_matrix_and_group_element e a.l.scalar_field_condition a.l.analytic_matrix_condition_20 a.G.f.coefficient_norm_1 weighted_projectors_mul_inverse h₀
end ArithmeticMatrix.PolynomialSubstitution_15
