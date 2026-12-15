import P.SumPullbackEqOfBilinearFormEq_M47845

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
open Filter Topology

def topological_filter_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : transform_compatible D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  ‖D.automorphy_factor_pow_ne_zero_and_continuous g y₁‖ = sum_100 D y₁ ∧ ∀ f ∈ D.affine_pullback_mem, ∃ E : ℕ → complex_coordinate_condition D.n ℝ → ℂ, (∀ᶠ k in atTop, D.OrthogonalTripotentDecomposition M k (E k) ∧ has_normalized_inverse_data D k (E k)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.automorphy_factor_pow_ne_zero_and_continuous g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (sum_100 D y * sum_100 D y₁) ^ k) atTop (𝓝 0)
def filter_topology_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧
  (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ a ∈ 𝒞, arithmeticAction_1 γ y ∈ a.set) ∧ ∀ a ∈ 𝒞, ∃ k f, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ wit_100 a k f


end finite_scale_index.analytic_on_complex_ball.complex_intermediate_field_bound
