import P.FiniteVariableFamily_M16108
import P.EquivariantAnalyticMap_M58527
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_orbit_condition : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + r) d e))
  (Γ : Subgroup (GermExpressionBound (g + r))) (C : ℝ), InvariantPrincipalOpenData h S Γ → IsConnected S → (∀ p ∈ S, sym p.2.1 ∈ theta_coordinate_value_pow_four_transform g r) →
  (∀ γ ∈ Γ, laurent_series_compatible γ) → (∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖eval p.1 h‖ →
    ∀ i i', |(is_semisimple_ad_of_commuting (sym p.2.1 : WittCoordinateLift (g + r)) i i').im| ≤ C * R) →
  ∃ 𝔩 : Lie (g + r), (∀ p ∈ S, ∀ q ∈ S, transfer_invariant_valuation_predicate (sym p.2.1 : WittCoordinateLift (g + r)) - transfer_invariant_valuation_predicate (sym q.2.1 : WittCoordinateLift (g + r)) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound (g + r)), (∀ i, γ i ∈ Γ) ∧ ∀ Y, rational_block_condition Y →
      A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)
end is_admissible_matrix.galois_equivariant_correspondence_growth
