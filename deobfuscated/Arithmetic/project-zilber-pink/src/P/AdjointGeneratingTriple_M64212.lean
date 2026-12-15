import Mathlib
import P.ExistsSymplecticActionWithShift_M65277
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def constantZero_1 : Prop := ∀ (κ : Type) [Fintype κ] (y : ℂ → κ → ℂ) (A : ℂ → κ → κ → ℂ) (t0 : ℂ),
  (∀ k, AnalyticAt ℂ (fun t => y t k) t0) → (∀ k l, AnalyticAt ℂ (fun t => A t k l) t0) →
    (∀ᶠ t in 𝓝 t0, ∀ k, deriv (fun s => y s k) t = ∑ l, A t k l * y t l) → y t0 = 0 → ∀ᶠ t in 𝓝 t0, y t = 0
def section_derivative_polynomial_condition : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)), IsOpen D → matrix_analytic_on ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) →
    (∀ i, matrix_analytic_on ℂ (exists_integral_adjoint_separator c i) D) ∧
    (∀ w ∈ D, ∀ i j, matrix_directional_derivative ℂ (exists_integral_adjoint_separator c j) w (Pi.single i 1) - matrix_directional_derivative ℂ (exists_integral_adjoint_separator c i) w (Pi.single j 1) =
      exists_integral_adjoint_separator c i w * exists_integral_adjoint_separator c j w - exists_integral_adjoint_separator c j w * exists_integral_adjoint_separator c i w) ∧
    ∀ (a : ℂ → d → ℂ) (u : ℂ), AnalyticAt ℂ a u → a u ∈ D →
      matrix_directional_derivative ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • exists_integral_adjoint_separator c i (a u)) * c (a u)
def analytic_domain_condition_5 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → section_derivative_polynomial_condition
def section_analytic_polynomial_condition : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ)
  (Δ : Set ℂ) (D : Set (d → ℂ)), ConvexAnalyticDomain a Δ D → (∀ i, matrix_analytic_on ℂ (ω i) D) → (∀ i p q, analytic_on_domain D fun w => ω i w p q) →
    ∃ mem_subfield_of_algebraic_sequence ∈ Δ, ∃ (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), (∀ i k, AnalyticAt ℂ (μ i k) (a mem_subfield_of_algebraic_sequence)) ∧
      ∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
def analytic_map_condition_6 : Prop := dedekind_valuation_condition_1 → is_compatible_lie_extension → exists_symplectic_action_with_shift → section_analytic_polynomial_condition
def analytic_section_polynomial_condition : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] (ω : d → (d → ℂ) → Matrix n n ℂ)
  (a : ℂ → d → ℂ) (mem_subfield_of_algebraic_sequence : ℂ) (K : Finset d) (μ : d → K → (d → ℂ) → ℂ), AnalyticAt ℂ a mem_subfield_of_algebraic_sequence →
    (∀ i, matrix_analytic_on ℂ (ω i) {a mem_subfield_of_algebraic_sequence}) → (∀ i k, AnalyticAt ℂ (μ i k) (a mem_subfield_of_algebraic_sequence)) →
    (∀ᶠ w in 𝓝 (a mem_subfield_of_algebraic_sequence), LinearIndependent ℂ (fun k : K => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w) →
    (∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, ∑ i, deriv (fun t => a t i) u • ω i (a u) = 0 ∧ ∀ j, ∑ i, deriv (fun t => a t i) u •
      (matrix_directional_derivative ℂ (ω j) (a u) (Pi.single i 1) - matrix_directional_derivative ℂ (ω i) (a u) (Pi.single j 1)) = 0) →
    ∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, ∀ j, ω j (a u) ∈ Submodule.span ℂ (Set.range fun i => ω i (a mem_subfield_of_algebraic_sequence))
def analytic_restriction_condition : Prop := constantZero_1 → analytic_section_polynomial_condition
def vector_submodule_of_matrix : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (a : ℂ → d → ℂ) (Δ : Set ℂ) (D : Set (d → ℂ)), ConvexAnalyticDomain a Δ D → matrix_analytic_on ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ u ∈ Δ, c (a u) = 1) → (∀ i p q, analytic_on_domain D fun w => exists_integral_adjoint_separator c i w p q) →
    ∃ mem_subfield_of_algebraic_sequence ∈ Δ, ∑ i, deriv (fun t => a t i) mem_subfield_of_algebraic_sequence • exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence) = 0 ∧
      is_matrix_lie_algebra (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence))) ∧
      ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i (a mem_subfield_of_algebraic_sequence))
def analytic_continuity_condition_16 : Prop := is_compatible_lie_extension → exists_symplectic_action_with_shift → section_derivative_polynomial_condition → section_analytic_polynomial_condition → analytic_section_polynomial_condition → vector_submodule_of_matrix
def differential_field_condition_11 : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (𝔥 : Submodule ℂ (Matrix n n ℂ)), IsOpen D → Convex ℝ D →
    matrix_analytic_on ℂ c D → (∀ w ∈ D, (c w).det ≠ 0) → (∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ 𝔥) →
    (∃ tez_100 ∈ D, c tez_100 = 1) → ∀ w ∈ D, c w ∈ HeightAxioms 𝔥
def analytic_composition_condition_2 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → constantZero_1 → section_derivative_polynomial_condition → differential_field_condition_11
def restricted_power_series_error_bound : Prop := ∀ (g : ℕ) (d : Type) [Fintype d] (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation g ℂ) (σ : (d → ℂ) → invariant_forms_submodule g) (w z : d → ℂ),
  matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {w} → AnalyticAt ℂ σ w → (∀ᶠ y in 𝓝 w, (exists_congruent_lift_of_small_coordinates y).toBlocks₁₂ = sym (σ y) * (exists_congruent_lift_of_small_coordinates y).toBlocks₂₂) →
    (exists_congruent_lift_of_small_coordinates w).det ≠ 0 → fderiv ℂ σ w z = 0 → ev (sym (σ w)) (matrix_directional_derivative ℂ exists_congruent_lift_of_small_coordinates w z * (exists_congruent_lift_of_small_coordinates w)⁻¹) = 0
def local_analyticity_condition : Prop := dedekind_valuation_condition_1 → restricted_power_series_error_bound
def analytic_polynomial_hypothesis_7 : Prop := ∀ (g : ℕ) (d1 d2 : Type) [Fintype d1] [Fintype d2] (τ : WittCoordinateLift g) (ω : d1 ⊕ d2 → upper_half_plane_relation g ℂ)
  (t : d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → ∑ i, t i • ω i = 0 → (∃ i, t (.inl i) ≠ 0) →
    ∃ E : Submodule ℂ (WittCoordinateLift g), Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E
def adjoint_mem_and_neg_eigenvalue : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1)
  (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition g d (coordinate_linear_map_2 g × coordinate_linear_map_2 g))) (Γ : Subgroup (GermExpressionBound g)) (𝔥 : Submodule ℂ (upper_half_plane_relation g ℂ))
  (s : (d → ℂ) → invariant_forms_submodule g) (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation g ℂ) (wei_121 : d → ℂ), InvariantPrincipalOpenData h S Γ → IsPreconnected S → Γ ≤ U.Γ →
    (∀ p ∈ S, p.2.1 ∈ U.Ω) → ContinuousAt s wei_121 → matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates {wei_121} → exists_congruent_lift_of_small_coordinates wei_121 = C.G (s wei_121) →
    (∀ᶠ w in 𝓝 wei_121, (w, s w, fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => exists_congruent_lift_of_small_coordinates w e.1 e.2) ∈ S ∧ s w ∈ C.W ∧ exists_congruent_lift_of_small_coordinates w * (C.G (s w))⁻¹ ∈ HeightAxioms 𝔥) →
    ∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)
def adjoint_eigenvalue_of_geometry : Prop := dedekind_valuation_condition_1 → differential_subfield_condition → adjoint_mem_and_neg_eigenvalue
def adjoint_translation_formula : Prop := ∀ (g : ℕ) (Γ : Subgroup (GermExpressionBound g)) (𝔥 : Submodule ℂ (upper_half_plane_relation g ℂ)) (N : Set (upper_half_plane_relation g ℚ)), is_matrix_lie_algebra 𝔥 →
  (∀ γ ∈ Γ, ∀ b ∈ isi_100 𝔥, period_relation_action ℂ γ b - b ∈ 𝔥) → (∀ a ∈ N, germ_subgroup_condition_1 ℂ Γ a) →
    ∀ z ∈ exists_uniform_witnesses (real_span_of_rational_matrices N : Set (upper_half_plane_relation g ℝ)), z.map ofReal ∈ 𝔥
def AdjointGeneratingTriple : Prop := ∀ (g : ℕ) (α : ℂ → invariant_forms_submodule g) (Δ : Set ℂ) (L : Submodule ℝ (upper_half_plane_relation g ℝ)), IsPreconnected Δ →
  AnalyticOnNhd ℂ α Δ → Set.MapsTo α Δ (weight_submonoid g) → ∀ mem_subfield_of_algebraic_sequence ∈ Δ, RelatedMatrixImages (lift_paired_indices (α mem_subfield_of_algebraic_sequence)) L →
    (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence) ∈ L) →
    ∀ u ∈ Δ, RelatedMatrixImages (lift_paired_indices (α u)) L ∧ lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence) ∈ L ∧
      Module.finrank ℝ ↥(L ⊓ pp (lift_paired_indices (α u))) = Module.finrank ℝ ↥(L ⊓ pp (lift_paired_indices (α mem_subfield_of_algebraic_sequence)))
def adjoint_generators_of_polynomial_atlas : Prop := complex_sequence_estimate → continuous_derivative_bound_3 → intersection_finrank_constant → AdjointGeneratingTriple
def bounded_hypersurface_condition_2 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1]
  [DecidableEq d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g) (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ),
    FermionicVacuumRelations C α ρ a → ∀ X : AnalyticLocalSection C α ρ a, ∃ mem_subfield_of_algebraic_sequence ∈ X.Δ, ∃ (S : Set (conjugate_point_condition g (d1 ⊕ d2) (coordinate_linear_map_2 g × coordinate_linear_map_2 g)))
      (Γ : Subgroup (GermExpressionBound g)) (𝔥 : Submodule ℂ (upper_half_plane_relation g ℂ)) (E : Submodule ℂ (WittCoordinateLift g)),
      Γ ≤ U.Γ ∧ InvariantPrincipalOpenData X.Q.h S Γ ∧ IsConnected S ∧ (∀ p ∈ S, p.2.1 ∈ U.Ω) ∧
      (∀ w ∈ X.D, (w, X.s w, fun e : coordinate_linear_map_2 g × coordinate_linear_map_2 g => X.exists_congruent_lift_of_small_coordinates w e.1 e.2) ∈ S ∧ ∀ j, exists_integral_adjoint_separator X.c j w ∈ 𝔥) ∧
      𝔥 = Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator X.c i (a mem_subfield_of_algebraic_sequence)) ∧ is_matrix_lie_algebra 𝔥 ∧ (∀ γ ∈ Γ, matrix_subspace_map_condition 𝔥 (period_relation_action ℂ γ)) ∧
      Module.finrank ℂ E + 1 ≤ Fintype.card d1 ∧ ∀ b ∈ 𝔥, ev (sym (α mem_subfield_of_algebraic_sequence)) b ∈ E
def arithmetic_polynomial_hypothesis_2 : Prop := exists_dvd_of_box_dimension → automorphic_period_and_dual_lattice_laws → analytic_growth_condition_3 → local_section_continuity_condition → vector_submodule_of_matrix → differential_field_condition_11 → restricted_power_series_error_bound → analytic_polynomial_hypothesis_7 → adjoint_mem_and_neg_eigenvalue → bounded_hypersurface_condition_2
def multivariate_polynomial_condition_29 : Prop := ∀ (g : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] (U : siegel_uniformization_1 g m) (v1 : invariant_forms_submodule g)
  (C : LocalSiegelChart U v1) (α : ℂ → invariant_forms_submodule g) (ρ : ℝ) (a : ℂ → d1 ⊕ d2 → ℂ), U.Ω ⊆ weight_submonoid g → FermionicVacuumRelations C α ρ a → AnalyticLocalSection C α ρ a →
    ∃ mem_subfield_of_algebraic_sequence ∈ ball (0 : ℂ) ρ, ∃ 𝔫 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ), (∀ b ∈ 𝔫, upper_half_plane_condition_1 b) ∧
      RelatedMatrixImages (lift_paired_indices (α mem_subfield_of_algebraic_sequence)) (real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
      (∀ᶠ u in 𝓝 mem_subfield_of_algebraic_sequence, lift_paired_indices (α u) - lift_paired_indices (α mem_subfield_of_algebraic_sequence) ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
      Module.finrank ℝ ↥(real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)) ⊓ pp (lift_paired_indices (α mem_subfield_of_algebraic_sequence))) + 2 ≤ 2 * Fintype.card d1
def polynomial_condition_of_generating_triple : Prop := complex_sequence_estimate → bounded_hypersurface_condition_2 → lattice_pair_integral_polynomial_condition → germ_subgroup_scalar_extension → lie_commutator_closure_condition → root_pairing_trichotomy_2 → analytic_continuity_hypothesis_2 → adjoint_translation_formula → multivariate_polynomial_condition_29
def analytic_polynomial_of_adjoint_generating_triple : Prop := lie_commutator_closure_condition → exists_local_siegel_curve_relations → local_period_chart_of_vacuum_relations → analytic_section_of_local_period_chart → AdjointGeneratingTriple → multivariate_polynomial_condition_29 → analytic_invariant_coordinates_of_nonconstant

theorem reduction_of_integral_polynomial_data (mon : lattice_pair_integral_polynomial_condition) (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : analytic_differential_of_dedekind_valuation) (derivation_coordinate_eq_sum : complex_sequence_estimate) (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (analytic_criterion : analytic_continuity_of_dedekind_valuation) (tensor_valuation_bound : derivative_bound_of_block_matrix) (c0 : uniformized_torsion_subgroup) (analytic_finite_family : analytic_local_inverse_criterion)
    (analytic_continuity_condition_68 : weierstrass_of_torsion_and_differential) (matrix_polynomial_condition_7 : analytic_continuity_condition_7) (analytic_condition_2 : continuous_parameter_condition) (c1 : analytic_weight_condition) (analytic_map_continuity_4 : differential_extension_of_lie_comparison) (analytic_continuity_13 : differential_subfield_of_analytic_continuity) (analytic_family_continuity : germ_subgroup_scalar_extension) (analytic_extension_condition_73 : lie_commutator_closure_condition)
    (a3 : root_pairing_trichotomy_2) (submodule_continuity : intersection_finrank_constant) (matrix_continuity_4 : analytic_continuity_of_sequence_estimate) (n0 : is_compatible_lie_extension) (n1 : exists_symplectic_action_with_shift) (continuity_condition_1 : analytic_chart_condition) (analytic_condition_3 : analytic_transition_condition_1) (finite_index_condition_51 : analytic_comparison_property)
    (polynomial_compatibility_14 : symplectic_action_continuity_condition) (eight_mul_sq_le_add_three_cube : analytic_continuity_bound_3) (mixed_sum_le_cube : analytic_continuity_of_extension_comparison) (analytic_condition_6 : analytic_continuation_of_torsion_and_action) (continuity_condition_11 : analytic_continuity_of_valuation_and_differential) (analytic_map_continuity_1 : analytic_growth_of_lie_extension) (continuity_condition_9 : analytic_local_condition) (exi_122 : constantZero_1)
    (analytic_condition : analytic_domain_condition_5) (matrix_entry_continuity : analytic_map_condition_6) (matrix_map_continuity : analytic_restriction_condition) (evr_100 : analytic_continuity_condition_16) (blm_100 : analytic_composition_condition_2) (continuity_condition_5 : local_analyticity_condition) (finite_family_condition_32 : analytic_polynomial_hypothesis_7)
    (t1 : adjoint_eigenvalue_of_geometry) (t2 : adjoint_translation_formula) (matrix_submodule_bound_combined : adjoint_generators_of_polynomial_atlas) (core : arithmetic_polynomial_hypothesis_2) (integral_base_of_positive_level : polynomial_condition_of_generating_triple) (analytic_condition_of_core_2 : analytic_polynomial_of_adjoint_generating_triple) : analytic_invariant_coordinates_of_nonconstant :=
  have h_loc_7459 := tensor_valuation_bound u1 derivation_coordinate_eq_sum deriv_eq_sub_base_value
  have a' := analytic_continuity_condition_68 c0 analytic_finite_family
  have nonarchimedean_sum_le_one_mul := continuity_condition_1 analytic_finite_family
  have nb := analytic_condition_3 n0
  have h_loc_14409 := eight_mul_sq_le_add_three_cube n0 polynomial_compatibility_14
  have bounded_aeval_int := analytic_condition u1 (mem_subfield_of_algebraic_sequence u1)
  analytic_condition_of_core_2 analytic_extension_condition_73 (mixed_sum_le_cube n1 nonarchimedean_sum_le_one_mul nb finite_index_condition_51) (analytic_condition_6 c0 n1 polynomial_compatibility_14) (continuity_condition_11 u1 analytic_finite_family) (matrix_submodule_bound_combined derivation_coordinate_eq_sum h_loc_7459 submodule_continuity)
    (integral_base_of_positive_level derivation_coordinate_eq_sum (core (c1 (analytic_criterion u1) a' (analytic_condition_2 a' matrix_polynomial_condition_7)) (analytic_map_continuity_4 (analytic_criterion u1)) (analytic_map_continuity_1 n0 n1 nonarchimedean_sum_le_one_mul nb h_loc_14409)
      (continuity_condition_9 u1 (mem_subfield_of_algebraic_sequence u1) n0 nonarchimedean_sum_le_one_mul nb h_loc_14409) (evr_100 n0 n1 bounded_aeval_int (matrix_entry_continuity u1 n0 n1) (matrix_map_continuity exi_122)) (blm_100 u1 (mem_subfield_of_algebraic_sequence u1) exi_122 bounded_aeval_int) (continuity_condition_5 u1) finite_family_condition_32
      (t1 u1 (analytic_continuity_13 (analytic_criterion u1)))) mon analytic_family_continuity analytic_extension_condition_73 a3 (matrix_continuity_4 derivation_coordinate_eq_sum) t2)
end SiegelGeometry.holds_for_admissible_forms
