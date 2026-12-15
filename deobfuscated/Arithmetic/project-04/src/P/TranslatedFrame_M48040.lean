import P.ContDiffClmApplyOfContDiff_M49245
import P.ModelLiftingPrinciples_M40020
import P.PrimeQuotientSubstitutionRelations_M50856

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Order DenseRationalPlaceSystem

def has_equivariant_lift {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def TranslatedFrame {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def period_integral_error_bound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → BoundaryInvariantPairing G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → TranslatedFrame c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def window_error_bound_for_grouped_weights : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.radial_contraction_condition → IsInvariantCoveringOn G π C.Ω → BoundaryInvariantPairing G C π c w μ a u → C.boundary_chart_condition β e σ r₀ →
  (∀ i, has_equivariant_lift G π (σ i) (TranslatedFrame c (m i))) → (∀ c, b = some c → c ∈ integral_family_over_fraction_field C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |window_bound_of_iterated_jump (fun t => ⇑(∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.finrank_adjoin_le_card_of_galois_labels * window_bound_of_iterated_jump (fun t v => √(etale_solution_det (fun t => ∑ᶠ x ∈ C.exists_nearby_value_with_bounded_finset (field_range_le_of_ratios_generate t), w x) t) * ‖v‖) b r

def abs_sum_frame_shifts_le_twice_delta : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), BoundaryBundleData G C π c s L →
  C.boundary_control L δ → C.boundary_chart_condition β e σ r₀ → (∀ i, has_equivariant_lift G π (σ i) (TranslatedFrame c (m i))) → |∑ i, m i| ≤ 2 * δ

def residue_degree_le_twice_of_equivariant_lifts : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BoundaryClosedFlags X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.radial_contraction_condition →
  IsInvariantCoveringOn G π C.Ω → AlternatingDefectBound c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.IsMeromorphicUnitAtCusp ψ → C.IsMeromorphicUnitAtCusp L →
  boundary_flag_estimate C π s L → (∃ t ∉ integral_family_over_fraction_field C, boundary_section_condition C π s (field_range_le_of_ratios_generate t)) →
  (∀ σ a, C.matrix_orbit_condition σ → complex_pullback_growth_condition σ ψ a → has_equivariant_lift G π σ (TranslatedFrame c (-a))) → C.residue_degree_eq_finrank_of_surjective ψ ≤ 2 * C.residue_degree_eq_finrank_of_surjective L

def exists_nonzero_boundary_flag_function : Prop := ∀ (X : Type) [TopologicalSpace X] (A : Tow_100 X) (i k : ℕ) (V : BoundaryClosedFlags (A.IterateUpperBound i) k)
  (L : A.IterateUpperBound i → ℝ) (c : ℝ), V.radial_contraction_and_connected → V.regular_real_function L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.con_101 h)).derivation_coordinate_valuation (L ∘ A.con_101 h))) →
    ∃ f : A.Z → ℂ, boundary_flag_estimate V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def analytic_function_differentiability : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), IsInvariantCoveringOn G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  has_equivariant_lift G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def analytic_derivative_bound_6 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), IsInvariantCoveringOn G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, has_equivariant_lift G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def analytic_regularity_condition_1 : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def analytic_function_derivative_condition : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : Space_1 n → X) (O : Set (Space_1 n)) (h : Space_1 n → ℂ), IsInvariantCoveringOn G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    has_equivariant_lift G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : Space_1 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def frobenius_lift_compatibility {X : Type} {n : ℕ} (T : PowerSeriesFrobeniusLift X n) (ζ : ℂ → Space_1 n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.prime_quotient_substitution_relations

def matrix_orbit_order_growth : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (T : PowerSeriesFrobeniusLift X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → Space_1 n), U.radial_contraction_and_connected → T.FiniteLeftContinuousFiltration U → T.isomorphic_blowup_sequences θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → frobenius_lift_compatibility T ζ →
    U.matrix_orbit_condition (T.ι ∘ ζ) ∧ complex_pullback_growth_condition (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def exists_differentiable_chart_factorization_test : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (T : Fin N → PowerSeriesFrobeniusLift X n),
  U.radial_contraction_and_connected → field_coordinate_relations U T → ∃ h, U.is_differentiable_function h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.matrix_orbit_condition σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, frobenius_lift_compatibility (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def analytic_convergence_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X) (T : PowerSeriesFrobeniusLift X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.radial_contraction_and_connected → T.FiniteLeftContinuousFiltration U → T.isomorphic_blowup_sequences θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.bounded_polynomial_representation_1 U θ →
  ∀ h_loc_4676 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, frobenius_lift_compatibility T ζ → ζ 0 ∈ ball h_loc_4676 ρ →
    A.MonotoneSubadditiveFunctional (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def analytic_derivative_condition_20 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X)
  (T : Fin N → PowerSeriesFrobeniusLift X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.radial_contraction_and_connected → field_coordinate_relations U T →
  (∀ γ, (T γ).isomorphic_blowup_sequences θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.bounded_polynomial_representation_1 U θ → A.boundary_weight_condition U θ

def analytic_differentiation_property : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X)
  (T : Fin N → PowerSeriesFrobeniusLift X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.radial_contraction_and_connected → field_coordinate_relations U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).isomorphic_blowup_sequences θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).ideal_character_condition Λ ∧
    (T γ).isomorphic_blowup_sequences κ fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ) → A.bounded_polynomial_representation_1 U θ → A.boundary_flag_growth_condition U κ Λ

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
