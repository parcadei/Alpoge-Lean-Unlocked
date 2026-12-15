import P.FiniteComparisonData_M80093

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation

def frobenius_lift_bifiltration_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ Λ (Q : WittCoordinateLift e) (Δ : PowerSeriesFrobeniusLift Λ Q) Z (ρ : ℝ), wit_100 e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ rational_matrix_point_condition Q U ∧ Δ.power_series_evaluation_condition ρ U ev g ∧
    RingBifiltration e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def singleton_height_prime_set_condition : Prop := uniform_matrix_algebra_condition fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.GaloisLevelCompatibility (e.v.σ ^ f) y y' u → ∃ u' ∈ exists_subgroup_matrix_decomposition D p 3, TwoPointTestFunction u u'
def finite_matrix_set_condition : Prop := uniform_matrix_algebra_condition fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → WittCoordinateLift e)
  (a : ι → transform_compatible D.n (EventuallyRingHom p)), multivariate_polynomial_analytic_hypothesis.Ari_100 p M → B < s.card → θ ∈ fib_100 D p → (∀ i ∈ s, complex_line_coefficient (P i) γ ∧ CompatibleValuationFamily (P i) ((P i).exists_congruent_factor θ) ∧ a i ∈ fib_100 D p ∧
    (∀ k, matrix_level_condition n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ matrix_level_condition N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ exists_subgroup_matrix_decomposition D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.eventual_transform_set ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ CompatibleValuationFamily ((P i).exists_congruent_factor η) (P j)

end finite_scale_index.RankedValueSpace
