import Mathlib
import P.IsIntegralOfPrimeLocalTests_M65323
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def dedekind_valuation_condition_1 : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E),
  (∀ (l m n : Type) [Fintype m] (f : E → Matrix l m 𝕜) (f' : E → Matrix m n 𝕜), matrix_analytic_on 𝕜 f s → matrix_analytic_on 𝕜 f' s →
    matrix_analytic_on 𝕜 (fun x => f x * f' x) s ∧
      ∀ x ∈ s, ∀ v, matrix_directional_derivative 𝕜 (fun y => f y * f' y) x v = matrix_directional_derivative 𝕜 f x v * f' x + f x * matrix_directional_derivative 𝕜 f' x v) ∧
  (∀ (m n : Type) (f : E → Matrix m n 𝕜), matrix_analytic_on 𝕜 f s → ∀ v, matrix_analytic_on 𝕜 (fun x => matrix_directional_derivative 𝕜 f x v) s ∧
    ∀ x ∈ s, ∀ v', matrix_directional_derivative 𝕜 (fun y => matrix_directional_derivative 𝕜 f y v) x v' = matrix_directional_derivative 𝕜 (fun y => matrix_directional_derivative 𝕜 f y v') x v) ∧
  ∀ (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜), matrix_analytic_on 𝕜 f s →
    AnalyticOnNhd 𝕜 (fun x => (f x).det) s ∧ matrix_analytic_on 𝕜 (fun x => (f x).adjugate) s ∧
      ((∀ x ∈ s, (f x).det ≠ 0) → matrix_analytic_on 𝕜 (fun x => (f x)⁻¹) s)
def matrix_inv_and_det_derivative_formulas : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (n : Type) [Fintype n] [DecidableEq n] (f : E → Matrix n n 𝕜) (x v : E), matrix_analytic_on 𝕜 f {x} → (f x).det ≠ 0 →
    matrix_directional_derivative 𝕜 (fun y => (f y)⁻¹) x v = -((f x)⁻¹ * matrix_directional_derivative 𝕜 f x v * (f x)⁻¹) ∧
    fderiv 𝕜 (fun y => (f y).det) x v = (f x).det * ((f x)⁻¹ * matrix_directional_derivative 𝕜 f x v).trace
def analytic_differential_of_dedekind_valuation : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas

def complex_sequence_estimate : Prop := ∀ (g : ℕ), ∀ τ ∈ exi_130 g, is_compatible_complex_structure_1 τ (coordinate_relation_set τ) ∧ upper_half_plane_condition (coordinate_relation_set τ) ∧
  ∀ a : upper_half_plane_relation g ℝ, a.map ofReal * fromRows τ (1 : WittCoordinateLift g) = 0 → a = 0
def mutual_dependence_and_separation_1 : Prop := ∀ (g : ℕ), (∀ τ ∈ exi_130 g, sym (scalar_tower_polynomial_comparison τ) = τ) ∧ (∀ v : invariant_forms_submodule g, scalar_tower_polynomial_comparison (sym v) = v ∧ (sym v).IsSymm) ∧
  (∀ v ∈ weight_submonoid g, act_on_analytic_coordinates 1 v = v) ∧ ∀ (γ : GermExpressionBound g), ∀ v ∈ weight_submonoid g, (den γ.1 (sym v)).det ≠ 0 ∧ act_on_analytic_coordinates γ v ∈ weight_submonoid g ∧
    integral_matrix_over_ring ℂ γ * fromRows (sym v) (1 : WittCoordinateLift g) = fromRows (sym (act_on_analytic_coordinates γ v)) (1 : WittCoordinateLift g) * den γ.1 (sym v) ∧
    ∀ γ' : GermExpressionBound g, act_on_analytic_coordinates (γ' * γ) v = act_on_analytic_coordinates γ' (act_on_analytic_coordinates γ v)
def analytic_coordinate_action_laws : Prop := ∀ (g : ℕ) (v : invariant_forms_submodule g), act_on_analytic_coordinates 1 v = v ∧ ∀ γ : GermExpressionBound g, (den γ.1 (sym v)).det ≠ 0 →
  AnalyticAt ℂ (act_on_analytic_coordinates γ) v ∧ sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) ∧
    integral_matrix_over_ring ℂ γ * fromRows (sym v) (1 : WittCoordinateLift g) = fromRows (sym (act_on_analytic_coordinates γ v)) (1 : WittCoordinateLift g) * den γ.1 (sym v) ∧
    ∀ γ' : GermExpressionBound g, den (γ' * γ).1 (sym v) = den γ'.1 (sym (act_on_analytic_coordinates γ v)) * den γ.1 (sym v) ∧
      act_on_analytic_coordinates (γ' * γ) v = act_on_analytic_coordinates γ' (act_on_analytic_coordinates γ v)
def analytic_continuity_of_dedekind_valuation : Prop := dedekind_valuation_condition_1 → analytic_coordinate_action_laws
def continuous_derivative_bound_3 : Prop := ∀ (g : ℕ), IsOpen (weight_submonoid g) ∧ matrix_analytic_on ℝ (lift_paired_indices (g := g)) (weight_submonoid g) ∧
  ∀ γ : GermExpressionBound g, AnalyticOnNhd ℂ (act_on_analytic_coordinates γ) (weight_submonoid g) ∧ ∀ v ∈ weight_submonoid g, lift_paired_indices (act_on_analytic_coordinates γ v) = period_relation_action ℝ γ (lift_paired_indices v)
def derivative_bound_of_block_matrix : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → mutual_dependence_and_separation_1 → continuous_derivative_bound_3
def orthogonal_projection_differential_condition : Prop := ∀ (g : ℕ), ∀ v ∈ weight_submonoid g, ∀ w : invariant_forms_submodule g,
  matrix_directional_derivative ℝ lift_paired_indices v (I • w) = -(lift_paired_indices v * matrix_directional_derivative ℝ lift_paired_indices v w) ∧ matrix_directional_derivative ℝ lift_paired_indices v w ∈ pp (lift_paired_indices v)
def differential_condition_of_derivative_bound : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → continuous_derivative_bound_3 → orthogonal_projection_differential_condition
def analytic_regularity_hypothesis : Prop := ∀ (g : ℕ), ∃ R : PolynomialMatrixRepresentation g (coordinate_linear_map_2 g × coordinate_linear_map_2 g),
  (∀ γ (b : upper_half_plane_relation g ℤ), R.ρ γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2) ∧
  ∀ a b : upper_half_plane_relation g ℝ, R.mal_100 a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2
def analytic_regularity_of_differential_condition : Prop := dedekind_valuation_condition_1 → complex_sequence_estimate → mutual_dependence_and_separation_1 → continuous_derivative_bound_3 → orthogonal_projection_differential_condition → analytic_regularity_hypothesis
def block_diagonal_replication_exists : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  (R : PolynomialMatrixRepresentation g p), ∃ R' : PolynomialMatrixRepresentation g (p × q), (∀ γ, R'.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧
    ∀ a, R'.mal_100 a = blockDiagonal fun _ => R.mal_100 a

def proj_comp_smul_add {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) :
    Matrix p p ℝ := B * (Bᵀ * H * B)⁻¹ * Bᵀ * H
def matrix_pair_invariant {p r : Type} [Fintype p] [Fintype r] [DecidableEq r] (H : Matrix p p ℝ) (B : Matrix p r ℝ) : ℝ :=
  Real.log (Bᵀ * H * B).det
def invariant_image_of_projection_trace_zero : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H A : Matrix p p ℝ) (B : Matrix p r ℝ), H.PosDef → (H * A).IsSymm → Function.Injective B.mulVec →
    0 ≤ (proj_comp_smul_add H B * A * (1 - proj_comp_smul_add H B) * A).trace ∧
    ((proj_comp_smul_add H B * A * (1 - proj_comp_smul_add H B) * A).trace = 0 → ∃ C : Matrix r r ℝ, A * B = B * C)
def coordinate_field : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (H K : ℂ → Matrix p p ℝ) (B : Matrix p r ℝ) (u0 : ℂ), matrix_analytic_on ℝ H {u0} → matrix_analytic_on ℝ K {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, matrix_directional_derivative ℝ H u w = H u * matrix_directional_derivative ℝ K u (I * w)) →
    Function.Injective B.mulVec → 0 ≤ etale_solution_det (fun u => matrix_pair_invariant (H u) B) u0 ∧
    (etale_solution_det (fun u => matrix_pair_invariant (H u) B) u0 = 0 → ∃ C : Matrix r r ℝ, matrix_directional_derivative ℝ K u0 1 * B = B * C)
def coordinate_field_of_extension_hypotheses : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → invariant_image_of_projection_trace_zero → coordinate_field
def smooth_action_condition_2 : Prop := (∀ (f : ℂ → ℝ) (u : ℂ), AnalyticAt ℝ f u → IsLocalMax f u → etale_solution_det f u ≤ 0) ∧
  (∀ (f f' : ℂ → ℝ) (c : ℝ) (u : ℂ), AnalyticAt ℝ f u → AnalyticAt ℝ f' u →
    etale_solution_det (fun z => f z + c * f' z) u = etale_solution_det f u + c * etale_solution_det f' u) ∧
  ∀ a u : ℂ, u ≠ a → AnalyticAt ℝ (fun t => Real.log ‖t - a‖) u ∧ etale_solution_det (fun t => Real.log ‖t - a‖) u = 0 ∧
    AnalyticAt ℝ (fun t => (‖t - a‖ ^ 2)⁻¹) u ∧ 0 < etale_solution_det (fun t => (‖t - a‖ ^ 2)⁻¹) u
def projective_image_homogenization_principle : Prop := ∀ (S : Finset ℂ) (ψ : ℂ → ℝ),
  (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
    (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ etale_solution_det f t ∧ f t ≤ ψ t) ∧
    ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
  (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
  (∀ ε > 0, ∀ᶠ t in Bornology.cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) →
  ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t'
def analytic_tangent_condition : Prop := smooth_action_condition_2 → projective_image_homogenization_principle
def analytic_differential_hypothesis_6 : Prop := ∀ f : ℂ → ℂ, DifferentiableOn ℂ f matrix_point_compatibility → Set.MapsTo f matrix_point_compatibility matrix_point_compatibility → ∀ u ∈ matrix_point_compatibility,
  (f I).im / exists_integral_lift_of_integer u ≤ (f u).im ∧ ‖f u - (starRingEnd ℂ) (f I)‖ ≤ exists_integral_lift_of_integer u * (f I).im
def prime_level_subgroup_1 : Prop := ∀ (g : ℕ), ∀ v0 ∈ weight_submonoid g, ∃ C : ℝ, ∀ β : ℂ → invariant_forms_submodule g, AnalyticOnNhd ℂ β matrix_point_compatibility →
  Set.MapsTo β matrix_point_compatibility (weight_submonoid g) → β I = v0 → ∀ u ∈ matrix_point_compatibility, ∀ i j, |lift_paired_indices (β u) i j| ≤ C * exists_integral_lift_of_integer u ^ 3
def elliptic_arithmetic_estimate_1 : Prop := analytic_differential_hypothesis_6 → prime_level_subgroup_1

def uniformized_torsion_subgroup : Prop := ∀ (d : Type) [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (wei_121 : d → ℂ) (frame_residual : ℂ),
  residue_weighted_subobject P wei_121 frame_residual = 0 → residue_weighted_subobject (Polynomial.derivative P) wei_121 frame_residual ≠ 0 → ∃ y : (d → ℂ) → ℂ, AnalyticAt ℂ y wei_121 ∧
    y wei_121 = frame_residual ∧ (∀ᶠ w in 𝓝 wei_121, residue_weighted_subobject P w (y w) = 0) ∧ ∀ᶠ q in 𝓝 (wei_121, frame_residual), residue_weighted_subobject P q.1 q.2 = 0 → q.2 = y q.1
def analytic_local_inverse_criterion : Prop := ∀ (κ : Type) [Fintype κ] (φ : (κ → ℂ) → κ → ℂ) (v : κ → ℂ), AnalyticAt ℂ φ v →
  Function.Injective (fderiv ℂ φ v) → ∃ ψ : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ ψ (φ v) ∧
    (∀ᶠ y in 𝓝 v, ψ (φ y) = y) ∧ ∀ᶠ z in 𝓝 (φ v), φ (ψ z) = z
def weierstrass_arithmetic_condition_12 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ) (q0 : EquivariantFiltrationFamily g e), Com_101 U Q wei_121 q0 → ∃ σ : (d → ℂ) → EquivariantFiltrationFamily g e,
    AnalyticAt ℂ σ wei_121 ∧ σ wei_121 = q0 ∧ ∀ᶠ p in 𝓝 (wei_121, q0), Com_101 U Q p.1 p.2 → p.2 = σ p.1
def weierstrass_of_torsion_and_differential : Prop := uniformized_torsion_subgroup → analytic_local_inverse_criterion → weierstrass_arithmetic_condition_12
def analytic_continuity_condition_7 : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ), MvPolynomial.eval wei_121 Q.h ≠ 0 → ∃ K : Set (EquivariantFiltrationFamily g e), IsCompact K ∧
    (∀ q ∈ K, q.1 ∈ U.Ω) ∧ ∀ᶠ w in 𝓝 wei_121, ∀ q, Com_101 U Q w q → ∃ γ ∈ U.Γ, exists_rational_matrix_polynomials γ q ∈ K
def local_section_analytic_continuity_condition : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)) (wei_121 : d → ℂ), MvPolynomial.eval wei_121 Q.h ≠ 0 → ∃ r > 0,
    ∃ 𝓑 : Set (((d → ℂ) → EquivariantFiltrationFamily g e) × Set (EquivariantFiltrationFamily g e)), 𝓑.Finite ∧
      (∀ w ∈ ball wei_121 r, MvPolynomial.eval w Q.h ≠ 0) ∧
      (∀ b ∈ 𝓑, AnalyticOnNhd ℂ b.1 (ball wei_121 r) ∧ IsOpen b.2 ∧
        ∀ w ∈ ball wei_121 r, (b.1 w).1 ∈ U.Ω ∧ ∀ q ∈ b.2, Com_101 U Q w q → q = b.1 w) ∧
      ∀ w ∈ ball wei_121 r, ∀ q, Com_101 U Q w q → ∃ γ ∈ U.Γ, ∃ b ∈ 𝓑, exists_rational_matrix_polynomials γ q ∈ b.2
def continuous_parameter_condition : Prop := weierstrass_arithmetic_condition_12 → analytic_continuity_condition_7 → local_section_analytic_continuity_condition
def exists_dvd_of_box_dimension : Prop := ∀ (g : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 g m)
  (Q : BlockNormalFormConditions d (m ⊕ e)), InvariantPrincipalOpenData Q.h (local_trivialization_of_constant_fibers U Q) U.Γ
def analytic_weight_condition : Prop := analytic_coordinate_action_laws → weierstrass_arithmetic_condition_12 → local_section_analytic_continuity_condition → exists_dvd_of_box_dimension
def analytic_differential_hypothesis : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ), h ≠ 0 →
  IsConnected {w : d → ℂ | MvPolynomial.eval w h ≠ 0}
def automorphic_period_and_dual_lattice_laws : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ p ∈ S,
    ∃ h_loc_13824 ≤ Γ, InvariantPrincipalOpenData h (connectedComponentIn S p) h_loc_13824
def differential_extension_of_lie_comparison : Prop := analytic_coordinate_action_laws → automorphic_period_and_dual_lattice_laws
def differential_extension_condition_2 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → S.Nonempty →
    ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S
def differential_extension_of_torsion : Prop := analytic_differential_hypothesis → differential_extension_condition_2
def differential_subfield_condition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ F : conjugate_point_condition g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℝ F p) →
    (∃ wei_121 σ, ContinuousAt σ wei_121 ∧ ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ F (w, σ w) = 0) → ∀ p ∈ S, F p = 0
def differential_subfield_of_analytic_continuity : Prop := analytic_coordinate_action_laws → differential_subfield_condition
def analytic_continuity_condition_33 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ →
    IsCoveringMapOn (fun p : S => p.1.1) {w | MvPolynomial.eval w h ≠ 0}
def analytic_continuity_transfer : Prop := analytic_coordinate_action_laws → analytic_continuity_condition_33
def analytic_extension_condition_41 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f matrix_point_compatibility →
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0) → ∀ u0 ∈ matrix_point_compatibility, ∀ q, (f u0, q) ∈ S →
      ∃ β : ℂ → EquivariantFiltrationFamily g e, AnalyticOnNhd ℂ β matrix_point_compatibility ∧ β u0 = q ∧ ∀ u ∈ matrix_point_compatibility, (f u, β u) ∈ S
def analytic_extension_of_continuity_conditions : Prop := analytic_coordinate_action_laws → analytic_continuity_condition_33 → analytic_extension_condition_41
end SiegelGeometry.holds_for_admissible_forms
