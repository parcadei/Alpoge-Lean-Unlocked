import P.NormKroneckerEqMul_M25832

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.X
open SiegelGeometry
variable {g : ℕ}

def witt_orbit_condition (Γ : Subgroup (GermExpressionBound g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (WittCoordinateLift g)) : Prop :=
  ∃ 𝒬 : Set (Set (WittCoordinateLift g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, coordinate_triple_condition (filtered_piece_le_homogeneous_image Γ) Γ S V Q ∧ complex_set_ideal_degree_condition K M (dim (filtered_piece_le_homogeneous_image Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | dyadic_derivation_condition Γ T ∧ Q ⊆ T} T ∧ subgroup_growth_condition_1 Γ ω' T) ∧
    ∀ W, coordinate_triple_condition (filtered_piece_le_homogeneous_image Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def uniform_complexity_condition (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) → ∀ S V, dyadic_derivation_condition Γ S → Closed_1 (filtered_piece_le_homogeneous_image Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → complex_intermediate_field_bound D K → is_bounded_polynomial_ideal K M δ V →
      witt_orbit_condition Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def directional_derivative_condition : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → uniform_complexity_condition g M (characteristic_locus g M) (exists_integral_lift_of_integer M)

end PolynomialMatrix_4.X
