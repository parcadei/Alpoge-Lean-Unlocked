import P.ExistsRingMapsWithNilpotentImages_M58304
import P.ImaginaryUnitSmulTwice_M98841
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def polynomial_elimination_condition_3 : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → complex_set_radius_condition P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ wronskian_bounds_of_group_data P ρ → C * Y ^ 2 ≤ k → ArithmeticHypotheses (complex_pair_condition P) k t 0
def polynomial_growth_condition_55 : Prop := ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)) (b o : d → ℂ) (ρ Y : ℝ), InvariantPrincipalOpenData h S Γ → conjugate_set_condition_1 S → (homogeneous_pullback_vanishing h b o).Finite →
  (homogeneous_pullback_vanishing h b o).Nonempty → complex_set_radius_condition (homogeneous_pullback_vanishing h b o) ρ → 1 ≤ Y → ((homogeneous_pullback_vanishing h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  bounded_orbit_condition Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (exists_invariant_of_bounded_degree S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : HasComplexityBound g) (k : ℕ), a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', ArithmeticHypotheses SplitLieQuotient k a a' ∧ a'.β a'.c = act_on_analytic_coordinates γ q.1

end SiegelGeometry.weighted_degree_sequence_condition
