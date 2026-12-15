import P.AnalyticLocalSection_M21610

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def signed_level_action_growth_bounds : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∃ c C : ℝ, 0 < c ∧ ∀ τ ∈ exi_130 g, ∀ T ∈ 𝒯, ∀ Y : ℝ, 0 ≤ Y →
  Real.exp (-Y) * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g ≤ ‖exists_bounded_eliminant_of_invariant_family M T τ‖ → ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ) ∧
    witt_lift_scale (arithmeticAction_1 γ.1 τ) ≤ C * (1 + Y) ∧ ∀ i j, |complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) i j| ≤ C * (1 + Y)
def multivariate_coefficient_condition : Prop := ∀ g (τ : ℂ → WittCoordinateLift g), DifferentiablePointGerm (exists_uniform_residue_bound τ) → (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ exi_130 g) →
  ∀ t : ℂ, ‖t‖ ≤ 1 / 2 → ((3 : ℝ) • finite_type_of_open_fiber_point (τ 0) - finite_type_of_open_fiber_point (τ t)).PosSemidef ∧ ((3 : ℝ) • finite_type_of_open_fiber_point (τ t) - finite_type_of_open_fiber_point (τ 0)).PosSemidef
def minimal_prime_count_and_generator_bounds : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔥 𝔫 : Lie g) τ N, lie_subspace_compatible 𝔥 τ → lie_subspace_compatible 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, subalgebra_compatibility (𝔫 : Set (upper_half_plane_relation g ℚ)) N'

end SiegelGeometry
