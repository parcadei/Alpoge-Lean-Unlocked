import P.PolynomialEliminationCondition_M33731
import P.ExistsResidueSpecialization_M33513
import P.SpecializeRenameEqAevalMap_M04426
import P.AdjointInvariantProjector_M89331
import P.DotProductSingletonWords_M27608
import P.ExistsQuarticThetaRelation_M07759

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.C
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation MvPolynomial
open PolynomialMethods (A ContainsSpecialLinear_1 HeightGrowthBounds IteratedIdealBounds ReductionCompatible GradedFractionGenerators FixedFieldGeneratorBounds mem_succ_of_bounded_iteration)
open PolynomialMethods.adjoint_mem_and_neg_eigenvalue (V PolarizedPeriodData)
open SiegelGeometry (WittCoordinateLift)
open PolynomialMatrix_4 (satisfies_lie_constraints lie_word_bound_condition polynomial_index_type_3)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_elimination_principle_2 : Prop := ∀ g r a M b R, PolynomialMatrix_4.Num_100 (g + 1) M b → b ≤ R → g + r + a ≤ R → ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
  (L : List (LinearApproximation.Mie_100 I)) (Y : (I → ℝ) → WittCoordinateLift (g + r)) (z : (I → ℝ) → V a) (s : polynomial_index_type_3 I), Fintype.card I ≤ A 9 R ∧ lie_word_bound_condition L 20 (A 9 R) ∧
  PolynomialMethods.adjoint_mem_and_neg_eigenvalue.AnalyticPolynomialMaps_1.AnalyticParametrization L z (A 9 R) ∧ (Function.Injective fun t => (Y t, z t)) ∧ (∀ t, Y t ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ s t ≠ 0) ∧
  (∀ p, differentiable_function_integral_estimate.witt_coordinate_lift_condition p → ∀ w ∈ PolarizedPeriodData a, ∃ t, Y t = p ∧ z t = w) ∧ (∀ i j, satisfies_lie_constraints L (A 9 R) fun t => Y t i j) ∧
  ∀ k, satisfies_lie_constraints L (A 9 R) fun t => s t * is_admissible_matrix.co M (Y t) k
def theta_coordinate_bound {g : ℕ} (r M : ℕ) (B : PeriodDomainRepresentation g) {κ : Type} (θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ) (𝔉 : complex_coordinate_condition B.D.n ℝ → Prop) (n c : ℕ) : Prop :=
  ∀ (e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ) (T : Finset (B.P r)) (v : B.P r → ι → ℤ) (f : β → MvPolynomial (is_admissible_matrix.is_admissible_complex_matrix g r M × κ) ℂ)
    (Q : L → MvPolynomial (ι ⊕ is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) ℂ), 0 < e → e ≤ n → Fintype.card ι ≤ n → 1 ≤ Y →
    (∀ k, PolynomialMatrix_4.CommonFormallyEtaleHypersurfaceChart Set.univ n (f k)) → (∀ l, (Q l).totalDegree ≤ n) →
    (∀ p ∈ T, differentiable_function_integral_estimate.witt_coordinate_lift_condition p.1 ∧ 𝔉 p.2 ∧ (∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ p) (f k) = 0) ∧
      (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (smooth_transition_chain_rule p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
    c * Y ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ (x : ℂ → B.P r) (d : ℂ → ι → ℂ), PowerSeriesIntegralModel x ∧ SiegelGeometry.DifferentiablePointGerm d ∧ x 0 = p ∧
      (d 0 = fun i => (v p' i : ℂ)) ∧ SiegelGeometry.complex_family_growth 1 d ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1,
        (∀ k, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ (x t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (smooth_transition_chain_rule (x t))) (Q l) = 0
def siegel_family_number_field_valuation_condition : Prop := ∀ g r (B : PeriodDomainRepresentation g) (μ : ℕ × ℕ), ∃ (L : Type) (Q : L → MvPolynomial (ArithmeticMatrix.N.FiniteRelationWitnesses B r ⊕ is_admissible_matrix.double_block_equiv (g + r) ⊕ Fin B.D.n) ℂ),
  (∀ l, (Q l).totalDegree ≤ (μ.1 + μ.2 + 2) * 3) ∧ ∀ d, ∀ x ∈ B.X r, (∀ l, eval (Sum.elim d (smooth_transition_chain_rule x)) (Q l) = 0) ↔ ArithmeticMatrix.N.CanonicalAnticommutationRelations μ d x
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def theta_coordinate_bound_of_height_growth : Prop := ∀ g M, differentiable_function_integral_estimate.Ari_100 6 g M → ∀ r (B : PeriodDomainRepresentation g) R, differentiable_function_integral_estimate.rep_top_eq_smul g r M R → HeightGrowthBounds B.D R → theta_coordinate_bound r M B ((S.C B.D).θ M) (ReductionCompatible B.D R) R (F R)
def polynomial_specialization_condition_6 : Prop := (∀ (D D' E : IsHypersurfacePresentation) e R y y', fib_100.analytic_polynomial_principle (E := E) e → HeightGrowthBounds D R → HeightGrowthBounds D' R → ReductionCompatible D R y → ReductionCompatible D' R y' → ReductionCompatible E (F R) (fib_100.thi_100 e y y')) ∧
  ∀ g (D : IsHypersurfacePresentation) ρ π R (τ : WittCoordinateLift g), fib_100.hypersurface_coordinate_condition D ρ π → g ≤ R → HeightGrowthBounds D R → (∀ i, IteratedIdealBounds R (ρ (Pi.single i 1))) → SiegelGeometry.Med_100 (1 / R) τ →
    ReductionCompatible D (F R) (π τ)
def exists_witness_with_power_bound : Prop := ∀ g r (B : PeriodDomainRepresentation g) R, g + r ≤ R → valuative_approximation B R → ∀ (N : ℕ) (l : B.L r) p, 1 ≤ N → is_admissible_matrix.period_matrix_bound_3 (1 / R) p.1 → ReductionCompatible B.D R p.2 →
  SmallRangeSequence l p → PolynomialExpressionBound l N → ∃ v, ArithmeticMatrix.N.ModularDivisibilityData l (F R * N ^ F R) v
def polynomial_elimination_hypothesis_5 : Prop := is_admissible_matrix.quartic_theta_matrix_submodule_condition → finite_scale_index.F.lie_trace_nondegeneracy → GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → polynomial_specialization_condition_6 F → exists_witness_with_power_bound (mem_succ_of_bounded_iteration F)
def multivariate_polynomial_condition_83 : Prop := polynomial_elimination_principle_2 → FixedFieldGeneratorBounds F → PolynomialMethods.adjoint_mem_and_neg_eigenvalue.nat_function_growth_condition_3 F → PolynomialMethods.AnalyticCoordinates.differential_integrality_property F S → theta_coordinate_bound_of_height_growth (mem_succ_of_bounded_iteration F) S
def valuation_extension_of_local : Prop := siegel_family_number_field_valuation_condition → GradedFractionGenerators F → theta_coordinate_bound_of_height_growth F S → polynomial_specialization_condition_6 F → exists_witness_with_power_bound F → intermediate_field_condition_18 (mem_succ_of_bounded_iteration F) S ∧ polynomial_extension_condition_19 (mem_succ_of_bounded_iteration F) S
end ArithmeticAlgebra.C
