import P.InvariantPolynomialCorrespondence_M99124

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : integral_matrix_polynomial_bound.PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (s : integral_matrix_polynomial_bound.ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
  (𝒜 : ∀ M, Set (integral_matrix_polynomial_bound.AnalyticLocalSection v C s M)) (Φ : ∀ {M} (a : integral_matrix_polynomial_bound.AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R)
def preserves_hypersurface : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), integral_matrix_polynomial_bound.Lift a φ →
  ∃ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def Adj_101 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : transform_compatible s.N ℂ), integral_matrix_polynomial_bound.WeightedPullbackData D D d α → a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x₁ (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) E₁ → C.GaloisLevelCompatibility σ y y' u →
    C.GaloisLevelCompatibility σ (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y') u₁ → ScaledFiltrationCompatibility u u₁ α β → a.power_series_evaluation_condition (σ'.comp x) y' E' → b.power_series_evaluation_condition (σ'.comp x₁) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β y') E₁' →
    E₁ * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α = k * E → E₁' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses β = k.map σ * E'
def good_reduction_at (D : IsHypersurfacePresentation) (p : ℕ) : Prop := ∀ d α, integral_matrix_polynomial_bound.WeightedPullbackData D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d' α' ∧
  integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ j) β ∧ integral_matrix_polynomial_bound.Eqv p 3 β 1 ∧ α = α' * β
end finite_scale_index.RankedValueSpace
