import P.ExistsRingMapsWithNilpotentImages_M58304
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def lie_subalgebra_polynomial_bound : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, lie_subspace_compatible 𝔥 τ → lie_subspace_compatible 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, subalgebra_compatibility (𝔫 : Set (upper_half_plane_relation g ℚ)) N'

end SiegelGeometry
