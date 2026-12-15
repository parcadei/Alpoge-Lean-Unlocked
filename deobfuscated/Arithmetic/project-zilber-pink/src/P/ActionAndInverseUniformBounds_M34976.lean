import P.ExistsRingMapsWithNilpotentImages_M58304
import P.PairedRepresentationBounds_M00384
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def action_and_inverse_uniform_bounds : Prop := ∀ g, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ exi_130 g, (∀ (γ : GermExpressionBound g) x, norm_kernel_descent (arithmeticAction_1 γ.1 τ) (integral_matrix_over_ring ℝ γ *ᵥ x) = norm_kernel_descent τ x) ∧
  (∀ B, 1 ≤ B → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ exi_130 g,
    (∀ (B μ : ℝ) (A : upper_half_plane_relation g ℝ), 0 ≤ μ → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data B (complex_of_rooted_direction_system τ') → (∀ x, norm_kernel_descent τ' (A *ᵥ x) ≤ μ ^ 2 * norm_kernel_descent τ x) →
      has_normalized_inverse_data (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : GermExpressionBound g, Eqv κ (arithmeticAction_1 γ.1 τ) (arithmeticAction_1 γ.1 τ')) ∧
      (∀ B, has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (κ * B) (complex_of_rooted_direction_system τ')) ∧
      ∀ (B : ℝ) (γ : GermExpressionBound g), τ' = arithmeticAction_1 γ.1 τ → has_normalized_inverse_data B (complex_of_rooted_direction_system τ) → has_normalized_inverse_data (C * B * κ) γ.1 ∧ has_normalized_inverse_data (C * B * κ) (γ⁻¹).1
def two_point_test_equivalence_bound : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → Pol_100 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := difference_eq_sum_self_pairings r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings r y u) (complexify_polynomial_1 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → hol_101 (complexify_polynomial_1 h) b o') ∧ eval o D ≠ 0 ∧ (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).Finite ∧
    (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).Nonempty ∧ ((homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o).ncard : ℝ) ≤ X ∧ complex_set_radius_condition (homogeneous_pullback_vanishing (complexify_polynomial_1 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → complex_coordinate_bound (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def interpolation_polynomial_degree_condition : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (conjugate_point_condition (g + g) (Option d) e)) (Γ : Subgroup (GermExpressionBound (g + g)))
  (ρ : Bool → Γ →* GermExpressionBound g), 2 ≤ X → Pol_100 X h → MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → conjugate_set_condition_1 S → IsConnected S →
  FilteredNilpotentGenerators S Γ ρ → (∀ γ ∈ Γ, congruent_at_prime 4 γ.1 1) → bounded_orbit_condition X S Γ → conjugate_point_bound c₀ X S →
  ∃ r y n β eve_101 T A a τ₀, PairedOrbitFiltration (complexify_polynomial_1 h) S Γ ρ X r y n β eve_101 T ∧ PairedRepresentationBounds c₀ ρ (exists_prime_support_log_norm_le S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : GermExpressionBound g, has_normalized_inverse_data (Real.exp (X ^ c)) (complex_of_rooted_direction_system (arithmeticAction_1 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (arithmeticAction_1 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, TwoPointTestFunction (fun u => invariant_form_block j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end SiegelGeometry.weighted_degree_sequence_condition
