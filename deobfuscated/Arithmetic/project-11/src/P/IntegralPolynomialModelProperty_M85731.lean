import P.GrowthDualityHypothesesOfSizeBounds_M14147
import P.MemBoundedLatticePointsIff_M71130
import P.MatrixDeterminantCondition_M31944
import P.WittAuxiliaryPolynomialOfCharP_M88124

namespace ExplicitBounds_1

theorem integral_polynomial_model_property : IntegralPolynomialModel.polynomial_tower_condition :=
  PolynomialDegreeBounds_1.growth_duality_hypotheses_of_size_bounds

theorem finite_matrix_criterion_2 : matrix_determinant_condition :=
  ExplicitBounds_1.matrix_determinant_condition_2 ExplicitBounds_1.finite_symplectic_action_condition

theorem weighted_polynomial_condition_of_prime_char :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      IntegralPolynomialModel.weighted_polynomial_condition_15 p K :=
  multivariate_polynomial_hypothesis_3.witt_auxiliary_polynomial_of_char_p

end ExplicitBounds_1
