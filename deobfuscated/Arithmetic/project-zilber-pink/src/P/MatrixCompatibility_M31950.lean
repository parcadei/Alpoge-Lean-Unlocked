import P.PeriodUniformization_M86938

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open is_adjoint_weight_basis

def matrix_compatibility : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ →
  RationalLieEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight_1 H₀ y' s₀ → RationalLieEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ com_120 ρ₀ a₀ φ₀, b * com_124 e₁ = com_124 e₁ * b) →
  EquivariantThetaMap ρ₀ h_loc_16503 a₀ (aeval_eq_zero_iff_of_prime_relation φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q → ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X → LieEndomorphismCompatibility D X α →
    l * α = α * t i → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e' → rational_matrix_bound_2 X e' → RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) → rational_matrix_bound_2 1 φ → φ * ι' = α * ι * φ₀ →
    bounded_presentation_embedding H₀ H ι' X X → determinant_product_equations H ι' s₀ s → AffineLieMorphism H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : transform_compatible m ℤ) A, 0 < N →
      A = (fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) '' ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l') → ∀ x ∈ A, ∀ x' ∈ A, ConjugatePeriodLattice (d * N) g 1 → (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g)ᵀ * ψ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g = ψ →
      multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g * (1 - e') = 1 - e' → bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) * (real_coordinate_matrix_1 ρ z x * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z x' * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) →
      ∃ γ ∈ D.norm_kronecker_eq_mul N, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ ∧ arithmeticAction_1 γ '' A = A ∧ arithmeticAction_1 γ x = x' ∧
        ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) * (real_coordinate_matrix_1 ρ z y * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z (arithmeticAction_1 γ y) * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g)

end finite_scale_index.PolynomialMatrixIntegrals
