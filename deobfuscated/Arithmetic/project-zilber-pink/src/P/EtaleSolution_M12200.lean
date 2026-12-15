import P.ExistsAdjoinCoeffsOfValuationCover_M62355
import P.ExistsBoundedEliminantOfInvariantFamil_M17148
import P.ExistsBoundedIndexSpanningFamily_M25899
import P.LocalNumberFieldEstimate_M25263

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.IntegralPolynomial_7
open Matrix finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.IntegralPolynomial_2 finite_scale_index.IsHypersurfacePresentation
open finite_scale_index.L (SurjectiveParabolicLieEndomorphism)
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
def local_number_field_estimate (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def prime_polynomial_hypothesis_1 : Prop := ∀ n (L : IntegralLieBracket n) (q : ℕ) [Fact q.Prime] (x : (transform_compatible n ℚ_[q])ˣ), (scaled_mul_mem_filtration L ℚ).det ≠ 0 → SurjectiveParabolicLieEndomorphism L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (transform_compatible n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ local_number_field_estimate n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ local_number_field_estimate n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime]
def EtaleSolution {X : Prop} {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (_ : X = uniform_matrix_algebra_condition Q) (e : RationalMatrixAlgebraConditions D C p)
    (c : ℕ) : Prop := Q e c
def PeriodGrowthBounds (e : RationalMatrixAlgebraConditions D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), ModularDivisibilityData e P γ θ g N N₁ → g.1 ∈ fib_100 D p →
  (∀ t ∈ T, IsTraceDualFrame N₂ t ∧ ∀ η, η = θ ∨ integral_matrix_candidates e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ fib_100 D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ IsTraceDualFrame 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def power_series_evaluation_condition (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), 3 < p → Q e
def intermediate_field_valuation_extension_property : Prop := power_series_evaluation_condition fun e => ∀ c₁ c₂ c₃ c₄ h_loc_8047, EtaleSolution (rfl : even_theta_relations_condition_5 = uniform_matrix_algebra_condition _) e c₁ → EtaleSolution (rfl : RankedValueSpace.valuation_reduction_principle = uniform_matrix_algebra_condition _) e c₂ → EtaleSolution (rfl : theta_valuation_condition = uniform_matrix_algebra_condition _) e c₃ →
  EtaleSolution (rfl : exists_pair_with_linear_pullback = uniform_matrix_algebra_condition _) e c₄ → EtaleSolution (rfl : eventually_subset_of_iterate_locus_closure = uniform_matrix_algebra_condition _) e h_loc_8047 → PeriodGrowthBounds e (2 * c₄ + h_loc_8047 + 1)
def prime_polynomial_condition : Prop := power_series_evaluation_condition fun {D C p _} e => ∀ c c₁ c₂ c₃, E.UnitRatioConditions D → PeriodGrowthBounds e c → EtaleSolution (rfl : even_theta_relations_condition_5 = uniform_matrix_algebra_condition _) e c₁ → EtaleSolution (rfl : RankedValueSpace.valuation_reduction_principle = uniform_matrix_algebra_condition _) e c₂ →
  0 < c₃ → EtaleSolution (rfl : differential_integrality_property = uniform_matrix_algebra_condition _) e c₃ → ∀ (P : WittCoordinateLift e) b γ u t θ N (w : ℕ → matrix_transformation_group D.n) w' 𝔱 U x, AnalyticParametrization P b γ → C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ →
    Nat.Coprime N p → RankedValueSpace.EvenAutomorphicFunctionConditions D t θ N → ad D.L ℝ P.y *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = 0 → TwoPointTestFunction (fun M => (w M).1) w' → FiniteComparisonData e γ θ w'⁻¹ 𝔱 →
    x ∈ D.analytic_sequence_of_auxiliary_hypotheses U P.y → (∀ z ∈ 𝔱, w' *ᵥ isa_101 p z ∈ root_span_mod p U) → (∀ M, Ari_100 p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, pairing_condition_of_abs_det_le (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → ArithmeticPolynomial_4.root_coroot_sequence_condition (local_number_field_estimate D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def relation_idempotent_presentation (n : ℕ) : ℕ := (4 * stable_under_bounded_equations.K n + 1) ^ n
def le_iterate_succ_of_le_cube (n k : ℕ) : ℕ := (n * (relation_idempotent_presentation n * (4 * stable_under_bounded_equations.K n) + 1) ^ (4 * stable_under_bounded_equations.K n) + 1 + 1) * (4 * stable_under_bounded_equations.K n) * relation_idempotent_presentation n + n * (n * (k * (relation_idempotent_presentation n * (4 * stable_under_bounded_equations.K n))))
def coordinate_subspace (n k : ℕ) : ℕ := ((2 * le_iterate_succ_of_le_cube n k + 3) * le_iterate_succ_of_le_cube n k * 2 * k + 1) * (n * n + 1)
def local_comparison_at_prime_power : Prop := power_series_evaluation_condition fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.UnitRatioConditions D → PeriodGrowthBounds e c → EtaleSolution (rfl : RankedValueSpace.valuation_reduction_principle = uniform_matrix_algebra_condition _) e c₂ → EtaleSolution (rfl : differential_integrality_property = uniform_matrix_algebra_condition _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (coordinate_subspace D.n (local_number_field_estimate D.n) + (coordinate_subspace D.n (local_number_field_estimate D.n) + 1) * coordinate_subspace D.n (local_number_field_estimate D.n)) ≤ c' →
  ∀ (P : WittCoordinateLift e) b γ u E f x w 𝔱 δ₀ δ, AnalyticParametrization P b γ → C.GaloisLevelCompatibility e.v.σ P.y P.y u → TwoPointTestFunction u γ → MatrixReduction.ProjectiveBoxChart C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    ArithmeticPolynomial_4.local_matrix_condition p (p ^ c') δ

end PolynomialMethods.IntegralPolynomial_7
