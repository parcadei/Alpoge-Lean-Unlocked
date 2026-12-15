import P.ExistsRingMapsWithNilpotentImages_M58304
import P.AevalPreservesCongruence_M08948
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def differential_polynomial_condition : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ y : HomogeneousDerivationPolynomial g ℝ, ∃ F : invariant_forms_submodule g → HomogeneousDerivationPolynomial g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ weight_submonoid g, (DomainScaleBound (lift_paired_indices w) (lift_paired_indices w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → has_normalized_inverse_data B (lift_paired_indices w) →
    (has_normalized_inverse_data μ y → has_normalized_inverse_data (B ^ c * μ) (F w)) ∧ (has_normalized_inverse_data μ (F w) → has_normalized_inverse_data (B ^ c * μ) ((DomainScaleBound (lift_paired_indices w) (lift_paired_indices w) ^ 2) y))
def differential_polynomial_hypothesis_2 : Prop := ∀ g c₀, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y Z : ℝ),
  PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (τ₀ false)) → Y ≤ Z → ∃ (v : HomogeneousDerivationPolynomial g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ has_normalized_inverse_data (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, root_coordinate_condition 𝔥 (τ false) ∧ HomogeneousMetricData 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def differential_relation_condition : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 (A : Set G) (B η : ℝ) (v : HomogeneousDerivationPolynomial g ℤ),
  Inv_100 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → HomogeneousMonomialCircuit (ρ false) A B → has_normalized_inverse_data B v → ∀ τ ∈ 𝒯, has_normalized_inverse_data B (complex_of_rooted_direction_system (τ false)) →
  DomainScaleBound (complex_of_rooted_direction_system (τ false)) (complex_of_rooted_direction_system (τ false)) (etale_solution_span_pow v) = 0 → η * B ^ c ≤ 1 → (∀ γ, GeneratedSublattice A c γ →
    has_normalized_inverse_data η ((DomainScaleBound (complex_of_rooted_direction_system (arithmeticAction_1 (ρ false γ).1 (τ false))) (complex_of_rooted_direction_system (arithmeticAction_1 (ρ false γ).1 (τ false))) ^ 2) (etale_solution_span_pow v))) →
  ∀ τ' ∈ 𝒯, DomainScaleBound (complex_of_rooted_direction_system (τ' false)) (complex_of_rooted_direction_system (τ' false)) (etale_solution_span_pow v) = 0
def lie_subspace_compatibility_bound : Prop := ∀ g c₀, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y : ℝ),
  PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), root_coordinate_condition 𝔥 (τ false) ∧
    subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, lie_subspace_compatible 𝔥 (τ' false)
def polynomial_derivative_hypothesis : Prop := ∀ g c₀, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y : ℝ) (α κ : GermExpressionBound g) b 𝔥 N v
  (K : ℕ), PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (arithmeticAction_1 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, root_coordinate_condition 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ exi_130 g → (fun j => cond j (arithmeticAction_1 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (arithmeticAction_1 κ.1 b) → s true ≠ arithmeticAction_1 κ.1 (s false) →
  projective_point_field_condition (s false) (Y ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates →
    ∀ v' : HomogeneousDerivationPolynomial g ℤ, IsFractionFieldImage K c fun γ =>
      Isr_100 l (germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹))
def differential_evaluation_condition : Prop := ∀ g c₀, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound g) 𝒯 A a τ₀ (Y : ℝ) (α : GermExpressionBound g) (T : G) 𝔥 N v
  (K : ℕ), PairedRepresentationBounds c₀ ρ 𝒯 A a τ₀ Y → has_normalized_inverse_data (Real.exp Y) (complex_of_rooted_direction_system (arithmeticAction_1 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, root_coordinate_condition 𝔥 (s false) →
  HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (arithmeticAction_1 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → PlaceSpecialization ((ρ false T).1 - 1) →
  projective_point_field_condition (s false) (Y ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates →
    IsFractionFieldImage K c fun γ => Isr_100 l (is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * T * γ⁻¹)).1 - 1))

end SiegelGeometry.weighted_degree_sequence_condition
