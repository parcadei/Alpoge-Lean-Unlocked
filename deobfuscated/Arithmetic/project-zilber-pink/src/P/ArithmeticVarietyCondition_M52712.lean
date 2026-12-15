import P.FiniteComparisonData_M80093
import P.EquivariantDomainMap_M96860

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Ari_100 polynomial_ideal_point_set_condition)
open MatrixReduction (ProjectiveBoxChart)

def simultaneous_centralizer_valuation_compatibility : Prop := ∀ n₀ : ℕ, uniform_matrix_algebra_condition fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → WittCoordinateLift e)
  (a : ι → transform_compatible D.n (EventuallyRingHom p)), Ari_100 p M → (M * N * p) ^ c < s.card → θ ∈ fib_100 D p → (∀ i ∈ s, complex_line_coefficient (P i) γ ∧ CompatibleValuationFamily (P i) ((P i).exists_congruent_factor θ) ∧
    a i ∈ fib_100 D p ∧ (∀ k, matrix_level_condition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ matrix_level_condition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ exists_subgroup_matrix_decomposition D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.eventual_transform_set ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ CompatibleValuationFamily ((P i).exists_congruent_factor η) (P j)
def prime_matrix_condition_14 : Prop := ∀ D : IsHypersurfacePresentation, ∃ (N₀ : ℕ) (𝒮 : Finset (transform_compatible D.n ℚ)), (∀ P ∈ 𝒮, polynomial_ideal_point_set_condition N₀ P) ∧ ∀ (p N : ℕ) (a : transform_compatible D.n (EventuallyRingHom p)), p.Prime →
  Lie.ProductFieldAutomorphism D.L a → matrix_level_condition N a → ∃ P ∈ 𝒮, ∃ d α, integral_matrix_polynomial_bound.WeightedPullbackData D D d α ∧ matrix_level_condition 1 (a⁻¹ * skew_adjoint_of_hermitian_contraction p (α * P))
def arithmetic_variety_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) 𝔱 x s, root_coordinate_condition_2 D 𝔱 x → root_datum_compatible D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end finite_scale_index.RankedValueSpace
