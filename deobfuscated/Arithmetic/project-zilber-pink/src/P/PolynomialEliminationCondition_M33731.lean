import P.IntermediateFieldSpecializationPrincip_M36625
import P.EventuallyReduceMulSpanPow_M71857

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open PolynomialMethods (HeightGrowthBounds)
open ArithmeticMatrix.J (sec_103)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def period_direct_sum_compatibility {g : ℕ} (r : ℕ) (B B' : PeriodDomainRepresentation g) (B₂ : PeriodDomainRepresentation (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : IsHypersurfacePresentation}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : RootCorootAxioms E₂.n, ∃ U : RootCorootAxioms B₂.E.n,
  (∀ N y, E₂.lie_subspace_compatible G y → E₂.subalgebra_compatibility G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.subalgebra_compatibility U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), SmallRangeSequence (B := B₂) (𝔥, U) (is_admissible_matrix.polynomial_sum_bound x.1 x'.1, fib_100.thi_100 e x.2 x'.2) ↔ LieFactorIsomorphism B B' e₂ 𝔥 G x x'
def polynomial_elimination_condition_3 : Prop := ∀ g r (B B' : PeriodDomainRepresentation g) (B₂ : PeriodDomainRepresentation (g + g)) e (E₂ : IsHypersurfacePresentation) e₂ R, fib_100.analytic_polynomial_principle (E := B₂.D) e → fib_100.analytic_polynomial_principle (E := E₂) e₂ → g ≤ R →
  valuative_approximation B R → valuative_approximation B' R → valuative_approximation B₂ R → HeightGrowthBounds E₂ R → period_direct_sum_compatibility r B B' B₂ e e₂ (F R)
def filtration_integrability_of_analytic_extension : Prop := ∀ F S, LocalScaleSystem F S → polynomial_elimination_condition_3 (PolynomialMethods.mem_succ_of_bounded_iteration F)
def polynomial_extension_condition_19 : Prop := power_series_evaluation_condition S 6 fun g M a _ R => ∀ (B₂ : PeriodDomainRepresentation (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), fib_100.analytic_polynomial_principle e₂ →
  valuative_approximation B₂ R → differentiable_function_integral_estimate.witt_coordinate_lift_condition s.1 → PolynomialMethods.ReductionCompatible a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ R (f k)) →
  (∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ PolynomialMethods.ReductionCompatible a.B.D R p.2 ∧ SmallRangeSequence (l p) (sec_103 e₂ s p) ∧ PolynomialExpressionBound (l p) N ∧
    ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, PowerSeriesIntegralModel x ∧ x 0 = p ∧ sec_103 e₂ s p ∈ analytic_sequence_of_auxiliary_hypotheses (l p') (sec_103 e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, lie_subspace_compatible k (sec_103 e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, sec_103 e₂ s (x t) ∈ analytic_sequence_of_auxiliary_hypotheses k (sec_103 e₂ s p)) →
      SiegelGeometry.complex_family_growth (1 + dyadic_quadratic_valuation_bound (k ⊓ l p') (sec_103 e₂ s p)) fun t => smooth_transition_chain_rule (x t)
def polynomial_reduction_principle_1 : Prop := point_direction_relation (fun F S => matrix_ring_condition F ∧ polynomial_elimination_condition_3 F ∧ intermediate_field_condition_18 F S ∧ polynomial_extension_condition_19 F S) number_field_degree_condition
end ArithmeticAlgebra
