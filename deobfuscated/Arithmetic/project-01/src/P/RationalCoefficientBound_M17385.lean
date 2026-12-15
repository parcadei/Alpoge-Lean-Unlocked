import Mathlib
import P.AdjointGeneratingTriple_M64212
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
    (β : ℂ → conjugate_point_condition G d e) : Prop where
  ana_103 : AnalyticOnNhd ℂ β matrix_point_compatibility
  mem : ∀ u ∈ matrix_point_compatibility, β u ∈ S
  inertia_action_of_finite_order : ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def analytic_weight_condition_3 (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def entire_function_condition (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def rational_coefficient_differential_condition : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f matrix_point_compatibility →
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → EquivariantFiltrationFamily G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β matrix_point_compatibility ∧ ∀ u ∈ matrix_point_compatibility, (f u, β u) ∈ S) ∧
      ∀ u ∈ matrix_point_compatibility, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = exists_rational_matrix_polynomials γ (β u)
def differential_of_continuity_and_extension : Prop := analytic_coordinate_action_laws → analytic_extension_condition_41 → rational_coefficient_differential_condition
def analytic_derivative_hypothesis_1 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ φ : conjugate_point_condition G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, exists_rational_matrix_polynomials γ p.2) = φ p) →
    (∀ (β : ℂ → conjugate_point_condition G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ etale_solution_det (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → analytic_weight_condition_3 fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def derivative_hypothesis_of_differential_conditions : Prop := differential_extension_condition_2 → differential_subfield_condition → projective_image_homogenization_principle → rational_coefficient_differential_condition → analytic_derivative_hypothesis_1
def theta_valuation_condition : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a matrix_point_compatibility → (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → entire_function_condition fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def theta_valuation_of_analytic_differential : Prop := analytic_differential_hypothesis → theta_valuation_condition
def analytic_differentiation_hypothesis : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e))
  (Γ : Subgroup (GermExpressionBound G)), InvariantPrincipalOpenData h S Γ → ∀ F : conjugate_point_condition G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, exists_rational_matrix_polynomials γ p.2) = F p) → (∀ β, Lift h S β → entire_function_condition fun u => F (β u)) →
    has_polynomial_relation_on S Prod.fst F
def analytic_differentiation_of_theta_valuation : Prop := analytic_coordinate_action_laws → analytic_differential_hypothesis → rational_coefficient_differential_condition → theta_valuation_condition → analytic_differentiation_hypothesis
def abs_re_weight_of_im_growth : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k matrix_point_compatibility → (∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, |(k u).im| ≤ C * (1 + u.im)) →
  analytic_weight_condition_3 fun u => |(k u).re|
def real_part_growth_reduction : Prop := analytic_differential_hypothesis_6 → abs_re_weight_of_im_growth
def analytic_differential_condition_52 : Prop := ∀ (g : ℕ) (β : ℂ → invariant_forms_submodule g), AnalyticOnNhd ℂ β matrix_point_compatibility → Set.MapsTo β matrix_point_compatibility (weight_submonoid g) →
  ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, (∀ p, ‖β u p‖ ≤ C * exists_integral_lift_of_integer u) ∧ ∀ i j, |lift_paired_indices (β u) i j| ≤ C * exists_integral_lift_of_integer u
def analytic_translation_condition : Prop := complex_sequence_estimate → mutual_dependence_and_separation_1 → continuous_derivative_bound_3 → analytic_differential_hypothesis_6 → analytic_differential_condition_52
def rational_coefficient_bound : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), matrix_analytic_on ℝ H {u0} → matrix_analytic_on ℝ K {u0} → matrix_analytic_on ℝ y {u0} → matrix_analytic_on ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrix_directional_derivative ℝ H u w = H u * matrix_directional_derivative ℝ K u (I * w) ∧
      H u * matrix_directional_derivative ℝ y u w = matrix_directional_derivative ℝ q u (I * w)) →
    0 ≤ etale_solution_det (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (etale_solution_det (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → matrix_directional_derivative ℝ y u0 1 = 0)
def trace_sqrt_derivative_criterion : Prop := dedekind_valuation_condition_1 → rational_coefficient_bound

end is_admissible_matrix.holds_for_admissible_forms
