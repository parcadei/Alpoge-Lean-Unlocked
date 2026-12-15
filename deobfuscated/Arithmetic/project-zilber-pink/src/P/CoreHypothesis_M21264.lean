import P.NormKroneckerEqMul_M25832

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.X
open SiegelGeometry

def core_hypothesis_3 : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed_1 (filtered_piece_le_homogeneous_image Γ) V → ∀ δ D K, complex_intermediate_field_bound D K → is_bounded_polynomial_ideal K M δ V → ∀ W, domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W →
    is_bounded_polynomial_ideal Set.univ M (exists_ring_maps_with_nilpotent_images 12 (characteristic_locus g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end PolynomialMatrix_4.X
