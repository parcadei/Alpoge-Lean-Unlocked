import P.ExistsRingMapsWithNilpotentImages_M58304
import P.InvariantSiegelFamily_M20259
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def nat_function_growth_condition_3 : Prop := ∀ (g c₀ : ℕ) (d : Type) [Fintype d], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → Fintype.card d ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 12 R₀ ∧
  ∀ (e : Type) [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (g + g) (Option d) e)) (Γ : Subgroup (GermExpressionBound (g + g)))
  (ρ : Bool → Γ →* GermExpressionBound g), 2 ≤ X → Pol_100 X h → MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → conjugate_set_condition_1 S → IsConnected S →
  FilteredNilpotentGenerators S Γ ρ → (∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1) → bounded_orbit_condition X S Γ → conjugate_point_bound c₀ X S →
  ∃ r y n β eve_101 T, PairedOrbitFiltration (complexify_polynomial_1 h) S Γ ρ X r y n β eve_101 T ∧
    ∀ s ∈ S, ∀ (𝔥 : Lie g) (N : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (K : ℕ) (κ : Fin n → GermExpressionBound g),
      root_coordinate_condition 𝔥 (sym (invariant_form_block false s.2.1)) → HomogeneousMetricData 𝔥 N v → (N : ℝ) ≤ Real.exp X →
      projective_point_field_condition (sym (invariant_form_block false s.2.1)) (X ^ c) ∨ ∃ ScaleDominates : ℕ, 0 < ScaleDominates ∧ (ScaleDominates : ℝ) ≤ Real.exp ((X + K) ^ c) ∧
        ∀ l : ℕ, l.Prime → ¬ l ∣ ScaleDominates → ∀ i,
          ((∃ b, TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧ TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates (κ i) b)) →
            invariant_form_block true s.2.1 ≠ act_on_analytic_coordinates (κ i) (invariant_form_block false s.2.1) → ∀ v' : HomogeneousDerivationPolynomial g ℤ, IsFractionFieldImage K c fun γ : Γ =>
              Isr_100 l (germ_derivation_polynomial (ρ true γ * κ i * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * κ i * (ρ false γ)⁻¹))) ∧
          (ρ false (T i) ≠ 1 → IsFractionFieldImage K c fun γ : Γ =>
            Isr_100 l (is_term_add ((ρ false (γ * T i * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * T i * γ⁻¹)).1 - 1)))

end SiegelGeometry.weighted_degree_sequence_condition
