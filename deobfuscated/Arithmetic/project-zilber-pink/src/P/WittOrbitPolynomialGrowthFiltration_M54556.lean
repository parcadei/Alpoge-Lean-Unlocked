import P.NormKroneckerEqMul_M42580

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate
open SiegelGeometry is_admissible_matrix MvPolynomial

def witt_orbit_polynomial_growth_filtration : Prop := ∀ g r M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound (g + r)), (∀ γ ∈ Γ, laurent_series_compatible γ) →
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed_1 (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g r M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      V = {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ P ∈ 𝒢, eval (hermitian_pairing_eq_twice_norm_sq M T) P = 0} →
      {W | domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W}.Finite ∧
      {W | domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W}.ncard ≤ ack 8 (δ + M + r) ∧
      ∀ W, domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W →
        PolynomialGrowthFiltration M (dim (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) W) (ack 8 (δ + M + r)) W
def orbit_weighted_height_condition : Prop := ∀ g n M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound g),
  (∀ γ : GermExpressionBound g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed_1 (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) V →
    ∀ (δ : ℕ) (𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g (n + 1) M) ℂ)), (∀ P ∈ 𝒢, ∃ k ≤ δ, P.IsHomogeneous k) →
      (∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (height_parameter_lift p t)) P = 0) →
      {W | domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W}.Finite ∧
      {W | domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W}.ncard ≤ ack 8 (δ + M + 2 * n + 2) ∧
      ∀ W, domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W →
        weighted_height_condition M (dim (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) W) (ack 8 (δ + M + 2 * n + 2)) W
end differentiable_function_integral_estimate
