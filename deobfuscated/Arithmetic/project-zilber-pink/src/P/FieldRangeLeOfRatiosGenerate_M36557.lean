import P.ValuationComparisonAtLevel_M51731
import P.CompatibleLevelOperators_M07053

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15
open Matrix MvPolynomial
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion valuation_subring_cover_condition valuation_comparison_at_level derivation_field_condition exists_common_zero_with_prescribed_values intermediate_field_valuation_condition_19
open analytic_on_complex_ball (sum_100)

def field_range_continuous_differential_condition : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def matrix_growth_condition_1 : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def derivation_with_prescribed_basis_values : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def differential_operator_continuity_condition : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : IsHypersurfacePresentation) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ)
def characteristic_locus : Set (Fin (differential_anticommutes_with_action D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def field_range_le_of_ratios_generate (v : Fin (differential_anticommutes_with_action D) → ℂ) : complex_coordinate_condition D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def directional_polynomial_function_condition (M w : ℕ) (s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (differential_anticommutes_with_action D + 1)) ℂ) (h : complex_coordinate_condition D.n ℝ → ℂ) : Prop := AnalyticParametrization D β ∧
  (∃ m, D.OrthogonalTripotentDecomposition M m h ∧ m + (w * (differential_anticommutes_with_action D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * exists_auxiliary_polynomial_degree_bound D β s y
end
def unit_valuation_locus_realization : Prop := ∀ D : IsHypersurfacePresentation, (∃ β, AnalyticParametrization D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, AnalyticParametrization D β → IsOpen (characteristic_locus D β) ∧ Convex ℝ (characteristic_locus D β) ∧
  Bornology.IsBounded (characteristic_locus D β) ∧ ContinuousOn (field_range_le_of_ratios_generate D β) (characteristic_locus D β) ∧
    ∃ cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def unit_ball_jacobian_sq_bound : Prop := ∀ (D : IsHypersurfacePresentation) β, AnalyticParametrization D β → ∃ C : ℝ, ∀ φ : (Fin (differential_anticommutes_with_action D) → ℂ) → Fin (differential_anticommutes_with_action D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (characteristic_locus D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * sum_100 D (field_range_le_of_ratios_generate D β (φ 0))
def polynomial_boundedness : Prop := ∀ (D D' : IsHypersurfacePresentation) α (N : ℕ) β β', D'.OrderedFamilyIso D α → (∀ i k, (α i k).den ∣ N) → 0 < N → AnalyticParametrization D β → AnalyticParametrization D' β' →
  Set.SurjOn (aeval_eq_zero_iff_of_prime_relation α) D'.X D.X ∧ ∃ (h : differential_anticommutes_with_action D' = differential_anticommutes_with_action D) (J : complex_coordinate_condition D'.n ℝ → Matrix (Fin (differential_anticommutes_with_action D')) (Fin (differential_anticommutes_with_action D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.DifferentiablePointGerm (fun y => (J y).det) ∧ (∀ f, D.DifferentiablePointGerm f → D'.DifferentiablePointGerm (fun x => f (aeval_eq_zero_iff_of_prime_relation α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      deriv_eval_eq_sum_linear_coeff_mul_deriv D' (β' i) (fun x => f (aeval_eq_zero_iff_of_prime_relation α x)) y = ∑ k, J y i k * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β (k.cast h)) f (aeval_eq_zero_iff_of_prime_relation α y)) ∧ ∀ M k f, D.OrthogonalTripotentDecomposition M k f →
        D'.OrthogonalTripotentDecomposition (M * N ^ 2 * (scaled_mul_mem_filtration D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (aeval_eq_zero_iff_of_prime_relation α y)
def valuation_subring_cover_condition : Prop := affine_embedding_principle fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, directional_polynomial_function_condition D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ BoundedArithmeticTheta D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (differential_anticommutes_with_action D + 1) + 1) (fun y => d * (lam * exists_auxiliary_polynomial_degree_bound D β s y ^ w)) s
def even_theta_size_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D₀, polynomial_differentiation_condition_1.has_valuation_pullback_bounds D₀ → ∀ n, ∃ (c : ℕ) (r : IsHypersurfacePresentation → ℕ → ℕ)
  (z : ∀ D M, complex_coordinate_condition D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, TaggedMatrixPreservation D M w (z D M) ((X + 2) ^ c) ∧ integral_matrix_candidates D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, AnalyticLocalSection D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ directional_polynomial_function_condition D β M w s 𝔇 h) ∧
  ∀ D' ι' M', valuative_differential_condition D' → bounded_presentation_embedding D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((X + Real.log N + 2) ^ c) d ∧ ∀ α, bounded_presentation_embedding D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.DifferentiablePointGerm j ∧ LieFactorIsomorphism D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (aeval_eq_zero_iff_of_prime_relation α y)) (z D' M')
theorem even_theta_size_transfer (S : DerivationEmbeddingInvariance) (h : even_theta_size_condition S) : polynomial_differentiation_condition_1.even_theta_size_condition S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_loc_23822 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_loc_23822; ⟨s, 𝔇, h5⟩, h4⟩
def analytic_continuation_of_valued_polynomial : Prop := unit_valuation_locus_realization → analytic_continuation_condition_1
def continuous_derivative_condition_25 : Prop := unit_valuation_locus_realization → polynomial_differentiation_condition_1.minor_vanishing_differential_condition → analytic_continuation_condition_1 → analytic_continuation_hypothesis
def differentiable_extension_condition_1 : Prop := unit_valuation_locus_realization → analytic_continuation_condition_1 → analytic_map_differential_bound
def theta_valuation_of_analytic_differential : Prop := unit_valuation_locus_realization → polynomial_boundedness → unlikely_intersection_height_bound_3 → galois_level_hom_compatibility → special_locus_height_condition → ∀ S, theta_valuation_condition S
def differential_continuity_condition_13 : Prop := absolute_value_hypothesis → unit_valuation_locus_realization → polynomial_differentiation_condition_1.minor_vanishing_differential_condition → field_range_continuous_differential_condition → matrix_growth_condition_1 → differential_operator_continuity_condition → valuation_subring_cover_condition
def intermediate_valuation_of_field_descent : Prop := absolute_value_hypothesis → unit_valuation_locus_realization → polynomial_differentiation_condition_1.minor_vanishing_differential_condition → field_range_continuous_differential_condition → derivation_with_prescribed_basis_values → unit_ball_jacobian_sq_bound → polynomial_boundedness → integral_lift_analytic_polynomial_hypothesis → valued_field_descent → polynomial_bound_off_small_set_transfer → valuation_extension_condition_1 → valuation_subring_cover_condition → intermediate_field_valuation_condition_73
def polynomial_filtration_condition_2 : Prop := ∀ S, unit_valuation_locus_realization → polynomial_differentiation_condition_1.valuation_extension_assumption → polynomial_differentiation_condition_1.analytic_differential_criterion → is_adjoint_weight_basis.even_theta_independence → polynomial_differentiation_condition_1.theta_relation_condition_2 S → theta_valuation_condition S → analytic_continuation_hypothesis → valuation_subring_cover_condition → intermediate_field_valuation_condition_73 → analytic_map_differential_bound → polynomial_differentiation_condition_1.valuation_frame_condition_3 → is_adjoint_weight_basis.analytic_differentiability_hypothesis_2 → is_adjoint_weight_basis.prime_power_window_integral_polynomial_condition → even_theta_size_condition S

end finite_scale_index.polynomial_differential_condition_15
