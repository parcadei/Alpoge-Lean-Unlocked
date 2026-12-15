import P.NormKroneckerEqMul_M25832

set_option autoImplicit false
namespace PolynomialMatrix_4
open SiegelGeometry

def uniform_genus_bound (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) → ∀ V, Closed_1 (filtered_piece_le_homogeneous_image Γ) V → ∀ δ, is_bounded_polynomial_ideal Set.univ M δ V →
    {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W}.Finite ∧ {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W → complex_set_ideal_degree_condition Set.univ M (dim (filtered_piece_le_homogeneous_image Γ) W) (C δ) W

def genus_bound_core_condition : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → uniform_genus_bound g M fun δ => ack 8 (δ + M)

end PolynomialMatrix_4
