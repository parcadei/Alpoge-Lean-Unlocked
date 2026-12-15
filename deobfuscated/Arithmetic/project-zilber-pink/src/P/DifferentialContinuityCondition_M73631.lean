import P.ExistsPositiveTraceRatio_M58780

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace F

def differentiability_continuity_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) U y, 0 < M → 3 ∣ M → D.lie_subspace_compatible U y → ∃ C : ℕ, ∀ (w : ℕ) (ι : Type) [Fintype ι]
  (f : ι → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M w (f i)) → (LinearIndependent ℂ fun i (x : D.analytic_sequence_of_auxiliary_hypotheses U y) => f i x) →
    Fintype.card ι ≤ C * (w + 1) ^ D.dyadic_quadratic_valuation_bound U y
def differential_continuity_condition_36 : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → ∃ (Φ : (Fin (D.dyadic_quadratic_valuation_bound U y) → ℂ) → complex_coordinate_condition D.n ℝ) (r : ℝ), 0 < r ∧ Φ 0 = y ∧
  (∀ w ∈ Metric.ball 0 r, Φ w ∈ D.analytic_sequence_of_auxiliary_hypotheses U y) ∧ DifferentiableOn ℂ (fun w => D.co D.y₀ (Φ w)) (Metric.ball 0 r) ∧
  Function.Injective (fderiv ℂ (fun w => D.co D.y₀ (Φ w)) 0)
def differential_continuity_condition_24 : Prop := ∀ D : IsHypersurfacePresentation, IsClosed D.X ∧ ContinuousOn (D.co D.y₀) D.X
def polynomial_derivative_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, 0 < M → D.Base M θ 𝒯 →
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ D.X, IsCompact K ∧ ∀ T ∈ 𝒯, ∀ y ∈ D.X,
    ε * ‖θ y‖ ^ T.card ≤ ‖∏ i ∈ T, θ y i‖ → y ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K
def differential_continuity_condition_14 : Prop := indexed_box_principle fun D _ κ _ θ => ∀ U y c₀, D.lie_subspace_compatible U y → ∀ q : Fin (D.dyadic_quadratic_valuation_bound U y + 1) → MvPolynomial κ ℂ,
  ∃ R : MvPolynomial (Fin (D.dyadic_quadratic_valuation_bound U y + 1)) ℂ, R ≠ 0 ∧
    ∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, θ x c₀ ≠ 0 → eval (SiegelGeometry.F.exists_intermediate_field_with_indep_generators θ c₀ x) (aeval q R) = 0
end F

end finite_scale_index
