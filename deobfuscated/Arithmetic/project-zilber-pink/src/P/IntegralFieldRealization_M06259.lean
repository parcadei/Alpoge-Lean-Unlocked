import P.ExistsIntermediateFieldDescent_M42255
import P.PowerSeriesEvaluationCondition_M24435

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra
open finite_scale_index ArithmeticMatrix MvPolynomial
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators FixedFieldGeneratorBounds mem_succ_of_bounded_iteration derivation_finset_prod is_dependent_over_set)
open differentiable_function_integral_estimate (ConjugateIntegralOrder)
open SiegelGeometry (HomogeneousEliminationData)

def IntegralFieldRealization {S S' : IndexedLocus} (R : S.Bou_100 S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → HomogeneousEliminationData (S.θ p) u → HomogeneousEliminationData (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, SiegelGeometry.scalar_extension_condition_1.ClosedProjectiveEmbedding f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ HomogeneousEliminationData (S.θ T) x ∧ HomogeneousEliminationData (S'.θ T') x'
def polynomial_orbit_condition_1 : Prop := ∀ b, ContainsSpecialLinear_1 b → ∃ ρ : ℂ, ConjugateIntegralOrder (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, is_dependent_over_set b x → σ x = x) ∧
  ∀ (S S' : IndexedLocus) (R : S.Bou_100 S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → GradedDomain R b → IntegralFieldRealization R ρ (A 20 b)
def polynomial_elimination_condition_49 : Prop := PolynomialMethods.K.minimal_prime_count_and_generator_bounds → PolynomialMethods.K.power_series_valuation_hypothesis → polynomial_orbit_condition_1
structure LocalScaleSystem (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance) : Prop where
  transfer_invariant_valuation_predicate : FixedFieldGeneratorBounds F
  not_countable_image_ball : ∀ D, PolynomialMethods.UnitRatioConditions (S.C D)
  nm : PolynomialMethods.ExplicitInequalities_1 F S
  red : PolynomialMethods.valuation_reduction_principle F
  complex_of_rooted_direction_system : PolynomialMethods.eventual_theta_arithmetic_bound F
  pairing_bound_of_geometric_decay : finite_scale_index.is_admissible_theta_system S
  embedding_comparison_of_general_type : period_representation_valuative_approximation F
def point_direction_relation (X Y : (ℕ → ℕ) → DerivationEmbeddingInvariance → Prop) : Prop := ∀ F S, LocalScaleSystem F S → X F S → Y (mem_succ_of_bounded_iteration F) S
def infinite_place_polynomial_bound : Prop := point_direction_relation intermediate_field_condition_18 number_field_degree_condition
def height_bound_of_valuation_bound : Prop := point_direction_relation intermediate_field_condition_18 intermediate_field_condition_11
def polynomial_specialization_condition_96 : Prop := point_direction_relation (fun F S => intermediate_field_condition_18 F S ∧ intermediate_field_condition_11 F S) period_growth_number_field_polynomial_condition
def valuation_and_frame_transfer : Prop := point_direction_relation period_growth_number_field_polynomial_condition fun F S => multivariate_polynomial_valuation_condition F S ∧ valuation_frame_condition_3 F S
def even_theta_compatibility_of_relation_conditions : Prop := ∀ F S, LocalScaleSystem F S → square_corner_number_field_condition F S → number_field_matrix_condition_6 F S → scale_dominates_or_differential_height_bound (derivation_finset_prod (mem_succ_of_bounded_iteration F)) S
def polynomial_degree_condition_39 : Prop := point_direction_relation (fun F S => multivariate_polynomial_valuation_condition F S ∧ number_field_degree_condition F S ∧ square_corner_number_field_condition F S ∧ number_field_matrix_condition_6 F S ∧ scale_dominates_or_differential_height_bound F S) fun F S => number_field_height_condition_12 F S ∧ arithmetic_analytic_bound_of_theta_frame F S
def polynomial_factor_condition_8 : Prop := point_direction_relation (fun F S => period_growth_number_field_polynomial_condition F S ∧ multivariate_polynomial_valuation_condition F S ∧ valuation_frame_condition_3 F S ∧ number_field_height_condition_12 F S) number_field_polynomial_bound_condition_1
def polynomial_elimination_condition_58 : Prop := ThetaDivisionTower → uniform_polynomial_growth_condition → differentiable_function_integral_estimate.square_corner_polynomial_condition → ∀ F S, LocalScaleSystem F S → valuation_frame_condition_3 F S → number_field_degree_condition F S → intermediate_field_condition_11 F S → arithmetic_analytic_bound_of_theta_frame F S → number_field_polynomial_bound_condition_1 F S → square_corner_polynomial_hypothesis_1 (derivation_finset_prod (derivation_finset_prod (mem_succ_of_bounded_iteration F))) S
end ArithmeticAlgebra
