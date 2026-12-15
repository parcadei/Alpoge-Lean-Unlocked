import P.IntermediateFieldSpecializationPrincip_M36625

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def valued_field_transfer_condition : Prop := power_series_evaluation_condition S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  PolynomialMatrix_4.is_relative_polynomial_zero_locus (a.B.X a.r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ PolynomialMethods.ReductionCompatible a.B.D R p.2 ∧ SmallRangeSequence l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, PowerSeriesIntegralModel x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ SmallRangeSequence l (x t)
def polynomial_specialization_condition_6 : Prop := ∀ g r (B : PeriodDomainRepresentation g) R, g ≤ R → valuative_approximation B R → ∀ x : B.P r, differentiable_function_integral_estimate.witt_coordinate_lift_condition x.1 → PolynomialMethods.ReductionCompatible B.D R x.2 → PolynomialMethods.ReductionCompatible B.E (PolynomialMatrix_4.E 9 R) (B.image_kernel_factorizations x)
def finset_condition_2 : Prop := point_direction_relation valued_field_transfer_condition intermediate_field_condition_11
end ArithmeticAlgebra
