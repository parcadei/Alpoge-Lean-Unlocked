import P.ExistsRingMapsWithNilpotentImages_M58304
import P.EquivariantCoordinateAlgebra_M96394
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def finite_matrix_condition_3 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ →
  (∀ N, Med_100 c τ → subalgebra_compatibility (optional_place_transition 𝔩) N → MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔩) X → ∃ N : ℕ, subalgebra_compatibility (optional_place_transition 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def reduced_period_coefficient_family_bound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), Med_100 c τ → LieWeightReduction 𝔩 τ →
  subalgebra_compatibility (optional_place_transition 𝔩) N → N ≤ X → MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) X → ∃ N', BoundedCoefficientFamily τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def conjugated_matrix_entry_quadratic_bound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : GermExpressionBound g) D v, Med_100 c τ → lie_subspace_compatible 𝔫 τ →
  lie_subspace_compatible 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → Med_100 c (arithmeticAction_1 γ.1 τ') → HomogeneousMetricData 𝔷 D v →
  ∀ a b i j, |((γ.1 * cont_diff_at_complex_linear_apply v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def matrix_finset_bound_1 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 15 R₀ ∧
  ∀ (τ : WittCoordinateLift g) (X Y : ℕ), Med_100 c τ → ∃ S : Finset (WittCoordinateLift g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : GermExpressionBound g), ultrafilter_bounded 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X → τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → ComplexVectorPairData 𝔫 t τ' →
    |(t * t).trace| ≤ Y → Med_100 c (arithmeticAction_1 γ.1 τ') → arithmeticAction_1 γ.1 τ' ∈ S
def finite_matrix_hypothesis_1 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (τ : WittCoordinateLift g) (k : Equ_100) (S : Finset (WittCoordinateLift g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, bou_100 k σ → ∃ (τ' : WittCoordinateLift g) (u : _) (γ : GermExpressionBound g), GaloisLevelCompatibility σ τ τ' u ∧ arithmeticAction_1 γ.1 τ' ∈ S) →
  ∃ k₁, GeneratedFunctionAlgebra M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def finite_matrix_condition_26 : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, lie_subspace_compatible 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
  BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end SiegelGeometry.finite_place_chordal_distance_properties
