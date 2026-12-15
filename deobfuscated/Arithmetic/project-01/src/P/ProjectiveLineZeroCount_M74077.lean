import Mathlib
import P.RationalCoefficientBound_M17385
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def exists_nonzero_coeff_expansion {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : coordinate_linear_map_2 g × coordinate_linear_map_2 g) γ => ((π γ).1 x.1 x.2 : ℚ))
def PlaceAveragingData {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ exists_nonzero_coeff_expansion π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def germ_action_condition {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* GermExpressionBound g) (R : Type) [Field R] (a : upper_half_plane_relation g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (integral_matrix_over_ring R (π γ) - 1) ∧
    ∀ b : upper_half_plane_relation g R, a * b - b * a = ∑ γ ∈ s, t γ • (period_relation_action R (π γ) b - b)
def invariant_form_coordinates {g : ℕ} (v : invariant_forms_submodule g) : upper_half_plane_relation g ℝ := -(Matrix.J (Fin g) ℝ * lift_paired_indices v)
def projective_line_zero_count {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def arithmetic_valuation_hypothesis_3 : Prop := ∀ g : ℕ, (∃ R : PolynomialMatrixRepresentation g (coordinate_linear_map_2 g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.mal_100 a = a) ∧ ∀ v, blo_100 R.Hp (lift_paired_indices v) = invariant_form_coordinates v) ∧
  ∃ R : PolynomialMatrixRepresentation g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.mal_100 a = 0
def analytic_polynomial_condition_113 : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → continuous_derivative_bound_3 → orthogonal_projection_differential_condition → arithmetic_valuation_hypothesis_3
def weighted_degree_sequence_condition : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : PolynomialMatrixRepresentation g p),
  (∀ R' : PolynomialMatrixRepresentation g q, (∃ Z : PolynomialMatrixRepresentation g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.mal_100 a = fromBlocks (R.mal_100 a) 0 0 (R'.mal_100 a)) ∧
    ∃ Z : PolynomialMatrixRepresentation g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : PolynomialMatrixRepresentation g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.mal_100 a = blockDiagonal fun _ => R.mal_100 a) ∧
    ∀ A, blo_100 Z.Hp A = blockDiagonal fun _ => blo_100 R.Hp A
def weighted_degree_of_theta_and_valuation_data : Prop := continuous_derivative_bound_3 → weighted_degree_sequence_condition
def mv_polynomial_relation_condition : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ exists_nonzero_coeff_expansion π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : PolynomialMatrixRepresentation g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def analytic_evaluation_condition_8 : Prop := arithmetic_valuation_hypothesis_3 → weighted_degree_sequence_condition → mv_polynomial_relation_condition
def differential_and_entire_of_lift : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ φ : conjugate_point_condition G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → conjugate_point_condition G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def analytic_continuity_of_differential_subfield : Prop := differential_subfield_condition → differential_and_entire_of_lift
def rel_101 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g : ℕ) (X : EquivariantAnalyticProjection S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : PolynomialMatrixRepresentation g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (blo_100 R.Hp (lift_paired_indices (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * projective_line_zero_count (R.ρ (X.π γ)) = projective_line_zero_count (R.ρ (X.π γ)) * P
def relation_witness_locus_of_continuation : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → continuous_derivative_bound_3 → differentiability_condition_46 → intermediate_field_analyticity_2 → differential_and_entire_of_lift → rel_101
def place_averaging_of_connected_invariant_open : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g : ℕ) (X : EquivariantAnalyticProjection S Γ g), PlaceAveragingData X.π
def analytic_coefficient_condition : Prop := weighted_degree_sequence_condition → mv_polynomial_relation_condition → rel_101 → place_averaging_of_connected_invariant_open
def analytic_polynomial_criterion_8 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g : ℕ) (X : EquivariantAnalyticProjection S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : PolynomialMatrixRepresentation g p), ∀ q ∈ S, ∀ q' ∈ S, R.mal_100 (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => projective_line_zero_count (R.ρ (X.π γ)) - 1)
def analytic_substitution_condition : Prop := arithmetic_valuation_hypothesis_3 → weighted_degree_sequence_condition → intermediate_field_analyticity_2 → analytic_polynomial_criterion_8
def intermediate_field_span_condition_1 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g : ℕ) (X : EquivariantAnalyticProjection S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, germ_action_condition X.π ℝ (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1))) ∧
    ∀ 𝔫, SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, germ_action_condition X.π ℚ a
def analytic_system_condition : Prop := analytic_regularity_hypothesis → arithmetic_valuation_hypothesis_3 → weighted_degree_sequence_condition → differential_independence_condition_5 → analytic_polynomial_criterion_8 → intermediate_field_span_condition_1
def TorsionPoints_1 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g), ∀ f ∈ exists_nonzero_coeff_expansion π, (fun γ => f γ⁻¹) ∈ exists_nonzero_coeff_expansion π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ exists_nonzero_coeff_expansion π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ exists_nonzero_coeff_expansion π ∧ w k ∈ exists_nonzero_coeff_expansion π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def analytic_polynomial_condition_37 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* GermExpressionBound g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ exists_nonzero_coeff_expansion π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ exists_nonzero_coeff_expansion π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def analytic_polynomial_of_torsion_points : Prop := TorsionPoints_1 → analytic_polynomial_condition_37
def analytic_evaluation_condition_6 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsConnected S → ∀ (g : ℕ) (X : EquivariantAnalyticProjection S Γ g) 𝔫,
    SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ exists_uniform_witnesses (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, period_relation_action ℚ (X.π γ) a ∈ 𝔫
def analytic_relation_condition_6 : Prop := complex_sequence_estimate → continuous_derivative_bound_3 → lie_commutator_closure_condition → root_pairing_trichotomy_2 → siegel_analytic_condition → analytic_evaluation_condition_6

end is_admissible_matrix.holds_for_admissible_forms
