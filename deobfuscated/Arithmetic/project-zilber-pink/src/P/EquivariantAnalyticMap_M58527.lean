import P.PairedRepresentationBounds_M00384
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.weighted_degree_sequence_condition
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility)
open MvPolynomial (eval)

section
variable {G G' : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure EquivariantAnalyticMap (S : Set (conjugate_point_condition G d e)) (Γ : Subgroup (GermExpressionBound G)) (f : invariant_forms_submodule G → invariant_forms_submodule G') (π : Γ →* GermExpressionBound G') (R : ℝ) : Prop where
  ana_103 : AnalyticOnNhd ℂ f Set.univ
  mem : ∀ p ∈ S, ‖p.1‖ ≤ R → f p.2.1 ∈ weight_submonoid G'
  modular_action_equivariance : ∀ γ : Γ, ∀ p ∈ S, f (act_on_analytic_coordinates γ.1 p.2.1) = act_on_analytic_coordinates (π γ) (f p.2.1)
structure IndependentGermFamily (h : MvPolynomial (Option d) ℂ) (S : Set (conjugate_point_condition G (Option d) e)) (Γ : Subgroup (GermExpressionBound G)) (X s : ℝ)
    (y : d → ℂ) (n : ℕ) (β : Fin n → ℂ → EquivariantFiltrationFamily G e) (eve_101 : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ matrix_point_compatibility, eval (difference_eq_sum_self_pairings s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  exists_integral_commutator_expansion : ∀ i, PolynomialIdentityWitness S s y (β i)
  all : ∀ β', PolynomialIdentityWitness S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ matrix_point_compatibility, β' u = exists_rational_matrix_polynomials γ (β i u)
  intertwining_operator_comparison : ∀ u ∈ matrix_point_compatibility, ∀ q, (difference_eq_sum_self_pairings s y u, q) ∈ S → ∃ β', PolynomialIdentityWitness S s y β' ∧ β' u = q
  eve_101 : ∀ i, 0 < eve_101 i ∧ (eve_101 i : ℝ) ≤ X ∧ ∀ u ∈ matrix_point_compatibility, β i (u + eve_101 i) = exists_rational_matrix_polynomials (T i).1 (β i u)
end
def analytic_map_exponential_equivalence : Prop := ∃ c : ℕ, ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (X : ℝ) (h : MvPolynomial (Option d) ℤ)
  (S : Set (conjugate_point_condition G (Option d) e)) (Γ : Subgroup (GermExpressionBound G)) (f : invariant_forms_submodule G → invariant_forms_submodule G') (π : Γ →* GermExpressionBound G'), 2 ≤ X → Pol_100 X h →
  MvPolynomial.X none ∣ h → InvariantPrincipalOpenData (complexify_polynomial_1 h) S Γ → IsConnected S → bounded_orbit_condition X S Γ → EquivariantAnalyticMap S Γ f π (Real.exp (X ^ c)) →
  ∃ s y n β eve_101 T, ∃ (A : Set Γ) (b o : Option d → ℂ) (σ : ℂ → EquivariantFiltrationFamily G e) (a : HasComplexityBound G') (k : ℕ),
    IndependentGermFamily (complexify_polynomial_1 h) S Γ X s y n β eve_101 T ∧ (∀ u ∈ matrix_point_compatibility, ‖difference_eq_sum_self_pairings s y u‖ ≤ Real.exp (X ^ c)) ∧ X ≤ X ^ c ∧
    a.projective_chart_valuation_estimate ∧ a.c = 0 ∧ Real.exp (-X ^ c) ≤ a.R ∧ (∀ t, a.β t = f (σ t).1) ∧
    (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ Real.exp (X ^ c)) ∧
    (∀ m Q : ℕ, 0 < Q → m ≤ Q → complex_coordinate_bound (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)) ∧
    Submonoid.closure A = ⊤ ∧ (k : ℝ) ≤ X ^ c ∧ (∀ γ ∈ A, ArithmeticHypotheses SplitLieQuotient k a (a.map (act_on_analytic_coordinates (π γ)))) ∧
    ∀ i (G'' : ℕ) (F : invariant_forms_submodule G' → invariant_forms_submodule G''), AnalyticOnNhd ℂ F (weight_submonoid G') → Set.MapsTo F (weight_submonoid G') (weight_submonoid G'') →
      Eqv (Real.exp (X ^ c)) (sym (F (a.β 0))) (sym (F (f (β i I).1)))
end is_admissible_matrix.galois_equivariant_correspondence_growth
