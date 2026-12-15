import Mathlib
import P.PeriodUniformization_M39459
import P.GeneralPosition_M55112
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e]
structure ConnectedInvariantPrincipalOpen (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + r) d e)) (Γ : Subgroup (GermExpressionBound (g + r))) : Prop where
  local_orbit_comparison : InvariantPrincipalOpenData h S Γ
  conn : IsConnected S
  admissible_on_group : ∀ γ ∈ Γ, laurent_series_compatible γ
  mem : ∀ p ∈ S, sym p.2.1 ∈ theta_coordinate_value_pow_four_transform g r
  scaled_span_pow_mul_mem : ∀ β, Lift h S β → ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ∀ i j, |(is_semisimple_ad_of_commuting (sym (β u).2.1) i j).im| ≤ C * (1 + u.im)
def invariant_tensor_condition {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition (g + r) d e)} {Γ : Subgroup (GermExpressionBound (g + r))} (X : InvariantTensorData_1 h S Γ g r) : Prop :=
  (∀ x, X.pr x = scalar_tower_polynomial_comparison (local_component_lifting (sym x)) ∧ X.v x = elliptic_quotient_parameter (sym x) ∧ X.s₁ x = (is_semisimple_ad_of_commuting (sym x)).map re ∧ X.s₂ x = (is_semisimple_ad_of_commuting (sym x)).map im) ∧
  ∀ γ : Γ, (X.π γ).1 = algebraic_descent_of_valuation_tests γ.1.1 ∧ exists_derivation_over_algebraic_extension γ.1.1 = rel_index_bound_and_finite_cover (integral_matrix_over_ring ℚ (X.π γ)) (X.b γ) (X.c γ)
def SequenceAlgebraTarget (Γ : Subgroup (GermExpressionBound (g + r))) (A : upper_half_plane_relation (g + r) ℚ) : Prop := ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound (g + r)),
  (∀ i, γ i ∈ Γ) ∧ ∀ Y, rational_block_condition Y → A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)
structure LieSubspaceCompatibility (B : Set (WittCoordinateLift (g + r))) (Γ : Subgroup (GermExpressionBound (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g) : Prop where
  exists_spanning_field_generators : ∀ T ∈ B, is_admissible_matrix.lie_subspace_compatible 𝔩 T ∧ B ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T ∧ ultrafilter_bounded 𝔫 (local_component_lifting T) ∧ ∀ T' ∈ B, local_component_lifting T' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔫 (local_component_lifting T)
  span : ∀ A ∈ 𝔩, SequenceAlgebraTarget Γ A
  shape : ∃ (v₀ : is_projective_tensor_power g r ℚ) (s₀ : IteratedIdealBounds r ℚ) (B₁ : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r), s₀.IsSymm ∧ IndicatorDecomposition 𝔫 B₁ L ∧
    RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 v₀ s₀) (mk false 𝔫 B₁ L) 𝔩
  eq_zero_of_orthogonal_brackets : ∀ a ∈ 𝔫, a ∈ exists_uniform_witnesses (𝔫 : Set (upper_half_plane_relation g ℚ))
  der_100 : ∀ γ ∈ Γ, laurent_series_compatible γ ∧ (∀ T ∈ B, arithmeticAction_1 γ.1 T ∈ B) ∧ RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension (algebraic_descent_of_valuation_tests γ.1)) 𝔫 𝔫
  least : ∀ 𝔪 : Lie g, (∀ T ∈ B, ∀ T' ∈ B, complex_of_rooted_direction_system (local_component_lifting T') - complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔪) → 𝔫 ≤ 𝔪
def subgroup_set_condition {G : ℕ} (Γ : Subgroup (GermExpressionBound G)) (𝒵 : Set (upper_half_plane_relation G ℂ × ℂ)) : Prop :=
  ∀ (k : ℕ) (Φ : MvPolynomial (coordinate_linear_map_2 G × coordinate_linear_map_2 G) ℂ), Φ.IsHomogeneous (2 * k) →
    (∀ z ∈ 𝒵, ∀ γ ∈ Γ, MvPolynomial.eval (fun x => (z.1 * integral_matrix_over_ring ℂ γ) x.1 x.2) Φ = MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ) →
    ∀ z ∈ 𝒵, MvPolynomial.eval (fun x => z.1 x.1 x.2) Φ =
      z.2 ^ (2 * k) * MvPolynomial.eval (fun x => (1 : upper_half_plane_relation G ℂ) x.1 x.2) Φ
def LieGeneratingWeights {n : Type} (c : (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) : Prop := ∀ ψ : (d → ℂ) → ℂ, AnalyticAt ℂ ψ a →
  (∃ D ∈ 𝓝 a, analytic_on_domain D ψ) → (∀ᶠ w in 𝓝 a, ∀ z, matrix_directional_derivative ℂ c w z = 0 → fderiv ℂ ψ w z = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def ThetaLevelHypotheses (γ : upper_half_plane_relation g ℂ) (𝔫 : Lie g) : Prop := (∀ z : upper_half_plane_relation g ℚ, (∀ a ∈ 𝔫, z * a = a * z) → γ * is_admissible_matrix.toC z = is_admissible_matrix.toC z * γ) ∧
  ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, γ * a * γ⁻¹ ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫
def lie_upper_half_plane_condition (𝔫 : Lie g) (c : upper_half_plane_relation (g + r) ℂ) : Prop := c ∈ symplecticGroup (Fin (g + r)) ℂ ∧
  (∀ j, c *ᵥ low ℂ g j = low ℂ g j ∨ c *ᵥ low ℂ g j = -low ℂ g j) ∧ ThetaLevelHypotheses (algebraic_descent_of_valuation_tests c) 𝔫
def bounded_lattice_pairs_of_mem (𝔫 : Lie g) (A : upper_half_plane_relation (g + r) ℂ) : Prop := ∃ a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator 0 a v S ∧
  (∀ z : upper_half_plane_relation g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * is_admissible_matrix.toC z = is_admissible_matrix.toC z * a) ∧ ∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * b - b * a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫
end

def analytic_continuity_condition_3 : Prop := ∀ (g r : ℕ) (x : invariant_forms_submodule (g + r)), sym x ∈ theta_coordinate_value_pow_four_transform g r → AnalyticAt ℂ (fun y => scalar_tower_polynomial_comparison (local_component_lifting (sym y))) x ∧
  matrix_analytic_on ℝ (fun y => elliptic_quotient_parameter (sym y)) {x} ∧ matrix_analytic_on ℝ (fun y => (is_semisimple_ad_of_commuting (sym y)).map re) {x} ∧ matrix_analytic_on ℝ (fun y => (is_semisimple_ad_of_commuting (sym y)).map im) {x} ∧
  ∀ z, matrix_directional_derivative ℝ (fun y => elliptic_quotient_parameter (sym y)) x (I • z) = -(complex_of_rooted_direction_system (local_component_lifting (sym x)) * matrix_directional_derivative ℝ (fun y => elliptic_quotient_parameter (sym y)) x z) ∧
    matrix_directional_derivative ℝ (fun y => (is_semisimple_ad_of_commuting (sym y)).map im) x (I • z) = matrix_directional_derivative ℝ (fun y => (is_semisimple_ad_of_commuting (sym y)).map re) x z -
      (2 : ℝ)⁻¹ • bilinear_operation_bound (elliptic_quotient_parameter (sym x)) (matrix_directional_derivative ℝ (fun y => elliptic_quotient_parameter (sym y)) x z)
def analytic_continuation_condition_27 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → analytic_continuity_condition_3
def continuity_bound_condition : Prop := ∀ (g r : ℕ), ∀ T ∈ exi_130 (g + r),
  tensor_pairing (finite_type_of_open_fiber_point (local_component_lifting T)) (elliptic_quotient_parameter T) (elliptic_quotient_parameter T) ≤ -((complex_of_rooted_direction_system T).toBlocks₁₂).trace
def analytic_continuation_condition_29 : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + r) d e)) Γ,
  ConnectedInvariantPrincipalOpen h S Γ → ∃ X : InvariantTensorData_1 h S Γ g r, invariant_tensor_condition X
def analytic_extension_condition_23 : Prop := nondegenerate_matrix_conditions → matrix_translation_half_bound → exists_action_period_matrix_bound → analytic_coordinate_action_laws → analytic_differential_condition_52 → analytic_continuity_condition_3 → continuity_bound_condition → analytic_continuation_condition_29
def theta_level_analytic_continuity_condition : Prop := ∀ (g r : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + r) d e)) Γ,
  ConnectedInvariantPrincipalOpen h S Γ → ∃ 𝔩 𝔫, LieSubspaceCompatibility ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫
def analytic_orbit_condition_1 : Prop := nondegenerate_matrix_conditions → continuous_polynomial_condition_36 → block_coordinate_linearity_and_recovery → matrix_translation_half_bound → exists_action_period_matrix_bound → upper_half_plane_action_laws → analytic_continuity_condition_11 → analytic_continuation_condition_5 → analytic_coordinate_action_laws → lattice_pair_integral_polynomial_condition → siegel_analytic_condition → intermediate_field_span_condition_1 → analytic_evaluation_condition_6 → analytic_continuation_condition_29 → singleton_height_bound_iff → polynomial_differentiation_condition_1 →
  number_field_valuation_criterion → theta_level_analytic_continuity_condition
def complex_analytic_condition : Prop := ∀ (g r : ℕ) (B : Set (WittCoordinateLift (g + r))) Γ 𝔩 𝔫, LieSubspaceCompatibility B Γ 𝔩 𝔫 → ∀ T ∈ B, ∀ h_arg_6425, B ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses h_arg_6425 T → 𝔩 ≤ h_arg_6425
def continuous_orbit_condition : Prop := nondegenerate_matrix_conditions → period_coordinate_list → continuous_polynomial_condition_36 → block_coordinate_linearity_and_recovery → matrix_translation_half_bound → upper_half_plane_action_laws → analytic_continuity_condition_11 → analytic_continuation_condition_5 → complex_analytic_condition
def analytic_continuity_condition_56 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (T : WittCoordinateLift (g + r)),
  (∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition (g + r) d e)) Γ, ConnectedInvariantPrincipalOpen h S Γ →
    (∃ wei_121 σ, ContinuousAt σ wei_121 ∧ ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ sym (σ w).1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) →
      ∀ q ∈ S, sym q.2.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) ∧
  ∀ (α : ℂ → invariant_forms_submodule (g + r)) (Δ : Set ℂ), IsPreconnected Δ → AnalyticOnNhd ℂ α Δ → (∀ u ∈ Δ, sym (α u) ∈ theta_coordinate_value_pow_four_transform g r) →
    ∀ u ∈ Δ, (∀ᶠ t in 𝓝 u, sym (α t) ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T) → ∀ t ∈ Δ, sym (α t) ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 T
def lie_extension_condition : Prop := continuous_derivative_bound_3 → differential_subfield_condition → upper_half_plane_action_laws → analytic_continuity_condition_3 → analytic_continuity_condition_56
def dedekind_arithmetic_condition_68 : Prop := ∀ (g r : ℕ) (𝔩 : Lie (g + r)) (α : ℂ → invariant_forms_submodule (g + r)), AnalyticAt ℂ α 0 →
  (∀ᶠ t in 𝓝 0, sym (α t) ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔩 (sym (α 0))) → sym (deriv α 0) ∈ eval_eq_sum_of_degree_cover 𝔩 (sym (α 0))
def period_domain_condition : Prop := continuous_derivative_bound_3 → upper_half_plane_action_laws → analytic_continuity_condition_3 → dedekind_arithmetic_condition_68
def valuation_extension_hypothesis_5 : Prop := ∀ (g r : ℕ) (B : Set (WittCoordinateLift (g + r))) Γ 𝔩 𝔫, LieSubspaceCompatibility B Γ 𝔩 𝔫 → B.Nonempty → ∀ γ ∈ Γ,
  congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) 1 ∨ congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) (-1) → ThetaLevelHypotheses (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)) 𝔫
def polynomial_filtration_of_analytic_hypotheses : Prop := nondegenerate_matrix_conditions → polynomial_continuity_condition_17 → continuous_polynomial_condition_36 → SiegelGeometry.card_common_zeros_le_of_not_dvd → matrix_translation_half_bound → exists_action_period_matrix_bound → valuation_extension_hypothesis_5
def subgroup_condition_on_adjugate_det_image : Prop := ∀ (G : ℕ) (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d (coordinate_linear_map_2 G × coordinate_linear_map_2 G))) Γ
  (extended_automorphy_subgroup : invariant_forms_submodule G → upper_half_plane_relation G ℂ) (s : (d → ℂ) → invariant_forms_submodule G) (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation G ℂ) (a : d → ℂ), InvariantPrincipalOpenData h S Γ → IsPreconnected S →
    (∀ p ∈ S, matrix_analytic_on ℂ extended_automorphy_subgroup {p.2.1} ∧ ∀ γ ∈ Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ extended_automorphy_subgroup (act_on_analytic_coordinates γ p.2.1) = ε • (integral_matrix_over_ring ℂ γ * extended_automorphy_subgroup p.2.1)) →
    (∀ β, Lift h S β → ∀ i j, entire_function_condition (fun u => extended_automorphy_subgroup (β u).2.1 i j) ∧ entire_function_condition fun u => (β u).2.2 (i, j)) →
    AnalyticAt ℂ s a → matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {a} → exists_congruent_lift_of_small_coordinates a = extended_automorphy_subgroup (s a) → (exists_congruent_lift_of_small_coordinates a).det ≠ 0 →
    (∀ᶠ w in 𝓝 a, (w, s w, fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => exists_congruent_lift_of_small_coordinates w x.1 x.2) ∈ S) → LieGeneratingWeights (fun w => exists_congruent_lift_of_small_coordinates w * (extended_automorphy_subgroup (s w))⁻¹) a →
    subgroup_set_condition Γ ((fun p : conjugate_point_condition G d (coordinate_linear_map_2 G × coordinate_linear_map_2 G) => ((of fun i j => p.2.2 (i, j)) * (extended_automorphy_subgroup p.2.1).adjugate, (extended_automorphy_subgroup p.2.1).det)) '' S)
def orbit_closure_condition : Prop := dedekind_valuation_condition_1 → is_compatible_lie_extension → differential_subfield_condition → analytic_differentiation_hypothesis → subgroup_condition_on_adjugate_det_image
def upper_half_plane_of_theta_level : Prop := ∀ (g r : ℕ) (Γ : Subgroup (GermExpressionBound (g + r))) 𝒵 (𝔫 : Lie g) τ, subgroup_set_condition Γ 𝒵 → SiegelGeometry.lie_subspace_compatible 𝔫 τ →
  (∀ γ ∈ Γ, laurent_series_compatible γ ∧ ThetaLevelHypotheses (algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℂ γ)) 𝔫) → ∀ z ∈ 𝒵, z.2 ≠ 0 → lie_upper_half_plane_condition 𝔫 (z.2⁻¹ • z.1)
def continuous_lift_condition : Prop := period_coordinate_list → lie_trace_nondegeneracy → matrix_translation_half_bound → upper_half_plane_of_theta_level
def padic_subfield_on_span_of_upper_half_plane : Prop := ∀ (g r : ℕ) (d : Type) [Fintype d] [DecidableEq d] (𝔫 : Lie g) (c : (d → ℂ) → upper_half_plane_relation (g + r) ℂ) a,
  matrix_analytic_on ℂ c {a} → c a = 1 → (∀ᶠ w in 𝓝 a, lie_upper_half_plane_condition 𝔫 (c w)) → ∀ A ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a), bounded_lattice_pairs_of_mem 𝔫 A
def lie_action_condition : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → block_coordinate_linearity_and_recovery → padic_subfield_on_span_of_upper_half_plane
def tagged_matrix_inverse_separation_condition : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) τ (N : Submodule ℂ (is_projective_tensor_power g r ℂ)) (x : is_projective_tensor_power g r ℂ), SiegelGeometry.lie_subspace_compatible 𝔫 τ →
  (∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * x ∈ N ∧ ∀ y ∈ N, a * y ∈ N) → ∃ y, x - y ∈ N ∧ ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * y = 0
def analytic_variation_condition : Prop := coefficientNorm_1 → lie_trace_nondegeneracy → tagged_matrix_inverse_separation_condition
def commutant_and_common_kernel_condition : Prop := ∀ (g : ℕ) (𝔫 : Lie g) τ (a : upper_half_plane_relation g ℂ), SiegelGeometry.lie_subspace_compatible 𝔫 τ → PlaceSpecialization a →
  (∀ z : upper_half_plane_relation g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → a * is_admissible_matrix.toC z = is_admissible_matrix.toC z * a) → (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, a * b - b * a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫) →
    ∃ ζ, a - ζ ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫 ∧ PlaceSpecialization ζ ∧ ζ * exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system τ) * ζ ∧ (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, ζ * b = b * ζ) ∧
      (∀ z, (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧ ∀ y, (∀ b ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫, b *ᵥ y = 0) → ζ *ᵥ y = 0
def analytic_section_condition : Prop := period_coordinate_list → lie_trace_nondegeneracy → commutant_and_common_kernel_condition
def continuous_extension_condition_15 : Prop := ∀ (g r : ℕ) (𝔫 : Lie g) (B : Submodule ℚ (is_projective_tensor_power g r ℚ)) (L : Sub r) (T : WittCoordinateLift (g + r))
  (H : Submodule ℂ (upper_half_plane_relation (g + r) ℂ)), IndicatorDecomposition 𝔫 B L → is_admissible_matrix.lie_subspace_compatible (mk false 𝔫 B L) T → (∀ a ∈ 𝔫, a ∈ exists_uniform_witnesses (𝔫 : Set (upper_half_plane_relation g ℚ))) →
    is_matrix_lie_algebra H → (∀ A ∈ H, bounded_lattice_pairs_of_mem 𝔫 A) → (∀ A ∈ mk false 𝔫 B L, ∀ (V : Submodule ℂ (upper_half_plane_relation (g + r) ℂ)) t a v S, PlaceSpecialization a → S.IsSymm →
      (∀ x ∈ H, ∀ z ∈ V, x * z - z * x ∈ V) → (∀ x ∈ H, x * bounded_aeval_of_common_denominator t a v S - bounded_aeval_of_common_denominator t a v S * x ∈ V) →
      is_admissible_matrix.toC A * bounded_aeval_of_common_denominator t a v S - bounded_aeval_of_common_denominator t a v S * is_admissible_matrix.toC A ∈ V) →
    ∀ A ∈ mk false 𝔫 B L, ∃ x ∈ H, ev T (is_admissible_matrix.toC A) = ev T x
def upper_half_plane_lift_condition : Prop := block_coordinate_linearity_and_recovery → upper_half_plane_action_laws → analytic_continuation_condition_5 → tagged_matrix_inverse_separation_condition → commutant_and_common_kernel_condition → continuous_extension_condition_15
def polynomial_filtration_condition_2 : Prop := ∀ (g r : ℕ) (B : Set (WittCoordinateLift (g + r))) Γ 𝔩 𝔫 (H : Submodule ℂ (upper_half_plane_relation (g + r) ℂ)), LieSubspaceCompatibility B Γ 𝔩 𝔫 →
  is_matrix_lie_algebra H → (∀ γ ∈ Γ, matrix_subspace_map_condition H (period_relation_action ℂ γ)) → (∀ A ∈ H, bounded_lattice_pairs_of_mem 𝔫 A) → ∀ T ∈ B, ∀ A ∈ 𝔩, ∃ x ∈ H, ev T (is_admissible_matrix.toC A) = ev T x
def polynomial_filtration_of_measure_continuity : Prop := block_coordinate_linearity_and_recovery → matrix_translation_half_bound → upper_half_plane_action_laws → analytic_continuity_condition_11 → continuous_extension_condition_15 → polynomial_filtration_condition_2

end is_admissible_matrix.holds_for_admissible_forms
