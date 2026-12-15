import P.AffineLieMorphism_M68479

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H
open Matrix Complex finite_scale_index.IsHypersurfacePresentation

def GradedWittAction {D : IsHypersurfacePresentation} (c : D.CompactDomainData) : Prop := ∃ π : Fin 5 → transform_compatible D.n ℚ, (∀ j, π 4 *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (c.N j)) ∧ ∑ a, π a = 1 ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∀ s : ℚ, 0 < s → D.OrderedFamilyIso D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def finite_matrix_condition_43 : Prop := ∀ D : IsHypersurfacePresentation, ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧ (∀ c ∈ 𝒞, GradedWittAction c) ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ c ∈ 𝒞, arithmeticAction_1 γ y ∈ c.set
def theta_exponential_bounds : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.CompactDomainData, ∃ C : ℝ, 0 < C ∧
  ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ theta_family_height D θ 𝒯 y ∧ theta_family_height D θ 𝒯 y ≤ C * Real.exp (-(‖y‖ / C))
def finite_matrix_condition_44 : Prop := finite_matrix_condition_43 → theta_exponential_bounds → polynomial_condition_over_number_field
def matrix_descent_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (k : ℕ), (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) → ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → C.GaloisLevelCompatibility σ x x' u → C.GaloisLevelCompatibility σ (aeval_preserves_congruence D α x) x'' u'' → ScaledFiltrationCompatibility u u'' α β →
    ∀ i j, σ (C.θ 3 (aeval_preserves_congruence D α x) i / (D.automorphy_factor_pow_ne_zero_and_continuous (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (aeval_preserves_congruence D β x') i / (D.automorphy_factor_pow_ne_zero_and_continuous (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
end finite_scale_index.H
