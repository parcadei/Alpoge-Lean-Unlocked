import Mathlib
import P.ProjCompSmulAdd_M24072
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def differentiability_condition_46 : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure AnalyticPlurisubharmonicFunction {g : ℕ} (φ : invariant_forms_submodule g → ℝ) : Prop where
  ana_103 : AnalyticOnNhd ℝ φ (weight_submonoid g)
  sub : ∀ (τ : ℂ → invariant_forms_submodule g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ weight_submonoid g → 0 ≤ etale_solution_det (fun z => φ (τ z)) u
  scaled_span_pow_mul_mem : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ weight_submonoid g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |lift_paired_indices v i j| ≤ X) → φ v ≤ C * Real.log X
def differential_continuity_condition_1 : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : PolynomialMatrixRepresentation g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    AnalyticPlurisubharmonicFunction (fun v => matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices v)) B) ∧
    ∀ (τ : ℂ → invariant_forms_submodule g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ weight_submonoid g →
      etale_solution_det (fun z => matrix_pair_invariant (blo_100 R.Hp (lift_paired_indices (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.mal_100 (matrix_directional_derivative ℝ (fun z => lift_paired_indices (τ z)) u 1) * B = B * C
def finite_norm_bound_of_continuous : Prop := dedekind_valuation_condition_1 → continuous_derivative_bound_3 → coordinate_field → differential_continuity_condition_1
def log_growth_on_upper_strip : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ φ : invariant_forms_submodule g' → ℝ, AnalyticPlurisubharmonicFunction φ →
    (∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f matrix_point_compatibility →
    (∀ u ∈ matrix_point_compatibility, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def analytic_local_continuity : Prop := analytic_coordinate_action_laws → analytic_extension_condition_41 → prime_level_subgroup_1 → log_growth_on_upper_strip
def analytic_neighborhood_condition_1 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ φ : invariant_forms_submodule g' → ℝ, AnalyticPlurisubharmonicFunction φ →
    (∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def analytic_neighborhood_of_height_bound : Prop := differential_extension_condition_2 → projective_image_homogenization_principle → log_growth_on_upper_strip → analytic_neighborhood_condition_1
def continuous_analytic_bound : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ (φ : invariant_forms_submodule g' → ℝ) (c : ℝ), ContinuousOn φ (weight_submonoid g') →
    (∀ γ : Γ, ∀ v ∈ weight_submonoid g', φ (act_on_analytic_coordinates (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ wei_121 σ, AnalyticAt ℂ σ wei_121 ∧ ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def analytic_extension_condition_37 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ L : Submodule ℝ (upper_half_plane_relation g' ℝ),
    (∃ wei_121 σ, AnalyticAt ℂ σ wei_121 ∧ ∀ᶠ w in 𝓝 wei_121, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, matrix_directional_derivative ℝ (fun y => lift_paired_indices (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, lift_paired_indices (X.pr p.2.1) - lift_paired_indices (X.pr p'.2.1) ∈ L
def analytic_uniformity_condition : Prop := continuous_derivative_bound_3 → differential_subfield_condition → analytic_extension_condition_37
def intermediate_field_analyticity_2 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : PolynomialMatrixRepresentation g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.mal_100 (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def intermediate_field_analyticity_of_translation : Prop := continuous_derivative_bound_3 → differentiability_condition_46 → differential_continuity_condition_1 → analytic_neighborhood_condition_1 → continuous_analytic_bound → analytic_extension_condition_37 → intermediate_field_analyticity_2
def is_automorphic_at {g : ℕ} (Γ : Subgroup (GermExpressionBound g)) (a : upper_half_plane_relation g ℝ) : Prop :=
  ∃ (s : Finset (GermExpressionBound g)) (c : GermExpressionBound g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : upper_half_plane_relation g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • period_relation_action ℝ γ b
def EffectiveFiberHypotheses : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      is_automorphic_at X.π.range (lift_paired_indices (X.pr q.2.1) - lift_paired_indices (X.pr q'.2.1))
def effective_fiber_hypotheses_of_bounds : Prop := analytic_regularity_hypothesis → block_diagonal_replication_exists → intermediate_field_analyticity_2 → EffectiveFiberHypotheses

def differential_independence_condition_5 : Prop := ∀ (g : ℕ) (U : Set (upper_half_plane_relation g ℚ)) (a : upper_half_plane_relation g ℝ),
  a ∈ real_span_of_rational_matrices U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def prime_power_differential_independence_condition : Prop := ∀ (g : ℕ) (Γ : Subgroup (GermExpressionBound g)) (a : upper_half_plane_relation g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (is_automorphic_at Γ a → germ_subgroup_condition_1 ℚ Γ (a.map l)) ∧ (upper_half_plane_condition_1 a → upper_half_plane_condition_1 (a.map l))
def germ_subgroup_scalar_extension : Prop := ∀ (g : ℕ) (Γ : Subgroup (GermExpressionBound g)),
  (∃ L : LieSubalgebra ℚ (upper_half_plane_relation g ℚ), ∀ a, a ∈ L ↔ upper_half_plane_condition_1 a ∧ germ_subgroup_condition_1 ℚ Γ a) ∧
  ∀ a, germ_subgroup_condition_1 ℚ Γ a → germ_subgroup_condition_1 ℝ Γ a ∧ germ_subgroup_condition_1 ℂ Γ a
def lie_commutator_closure_condition : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)),
  (∀ a ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)), ∀ b ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)),
    a * b - b * a ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ))) ∧
  ((∀ a ∈ 𝔫, upper_half_plane_condition_1 a) → ∀ a ∈ real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g ℚ)), upper_half_plane_condition_1 a)
def analytic_regularity_4 : Prop := complex_sequence_estimate → continuous_derivative_bound_3 → EffectiveFiberHypotheses → differential_independence_condition_5 → prime_power_differential_independence_condition → germ_subgroup_scalar_extension → lattice_pair_integral_polynomial_condition
def root_pairing_trichotomy_2 : Prop := ∀ (g : ℕ) (J : upper_half_plane_relation g ℝ) (L : Submodule ℝ (upper_half_plane_relation g ℝ)), upper_half_plane_condition J → (∀ a ∈ L, upper_half_plane_condition_1 a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → RelatedMatrixImages J L → L ⊓ pp J ≤ exists_uniform_witnesses (L : Set (upper_half_plane_relation g ℝ))
def intersection_finrank_constant : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → upper_half_plane_relation g ℝ)
  (L : Submodule ℝ (upper_half_plane_relation g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ RelatedMatrixImages (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def analytic_continuity_hypothesis_2 : Prop := ∀ (g : ℕ), ∀ τ ∈ exi_130 g, ∀ (L : Submodule ℝ (upper_half_plane_relation g ℝ)) (E : Submodule ℂ (WittCoordinateLift g)),
  L ≤ pp (coordinate_relation_set τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def analytic_continuity_of_sequence_estimate : Prop := complex_sequence_estimate → analytic_continuity_hypothesis_2
def differential_independence_3 : Prop := ∀ (g : ℕ) (J : upper_half_plane_relation g ℝ) (L : Submodule ℝ (upper_half_plane_relation g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → RelatedMatrixImages J L →
    RelatedMatrixImages J ((L ⊓ pp J) ⊔ exists_uniform_witnesses ((L ⊓ pp J : Submodule ℝ _) : Set (upper_half_plane_relation g ℝ))) ∧
    ∀ b ∈ L, RelatedMatrixImages b ((L ⊓ pp J) ⊔ exists_uniform_witnesses ((L ⊓ pp J : Submodule ℝ _) : Set (upper_half_plane_relation g ℝ)))
def siegel_analytic_condition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : EquivariantAnalyticProjection S Γ g'), ∀ 𝔫, SymplecticLieConditions ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (upper_half_plane_relation g' ℚ),
      real_span_of_rational_matrices (𝔫 : Set (upper_half_plane_relation g' ℚ)) ⊓ pp (lift_paired_indices (X.pr p.2.1)) ≤ real_span_of_rational_matrices (𝔪 : Set (upper_half_plane_relation g' ℚ)) → 𝔫 ≤ 𝔪
def siegel_condition_of_analytic_hypotheses : Prop := complex_sequence_estimate → continuous_derivative_bound_3 → orthogonal_projection_differential_condition → analytic_extension_condition_37 → lie_commutator_closure_condition → intersection_finrank_constant → differential_independence_3 → siegel_analytic_condition

theorem analytic_criterion_of_differential_bounds (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : analytic_differential_of_dedekind_valuation) (derivation_coordinate_eq_sum : complex_sequence_estimate) (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (analytic_criterion : analytic_continuity_of_dedekind_valuation) (tensor_valuation_bound : derivative_bound_of_block_matrix) (coordinate_ratio_bound : differential_condition_of_derivative_bound) (eventually_det_norm_controls_sum : analytic_regularity_of_differential_condition)
    (hs : block_diagonal_replication_exists) (translate_bound_of_nilpotent_ad : invariant_image_of_projection_trace_zero) (shifted_commutator_sandwich_eq_zero : coordinate_field_of_extension_hypotheses) (differential_norm_bound : smooth_action_condition_2) (mul_106 : analytic_tangent_condition) (ring_differentiability : analytic_differential_hypothesis_6) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : elliptic_arithmetic_estimate_1) (polynomial_condition_7 : analytic_differential_hypothesis)
    (differential_extension_condition_holds : differential_extension_of_torsion) (analytic_continuity_13 : differential_subfield_of_analytic_continuity) (polynomial_condition_after_extension : analytic_continuity_transfer) (analytic_condition_after_extension : analytic_extension_of_continuity_conditions) (norm_continuity_condition : differentiability_condition_46) (matrix_norm_estimate_1 : finite_norm_bound_of_continuous) (analytic_family_condition_11 : analytic_local_continuity)
    (analytic_continuity_20 : analytic_neighborhood_of_height_bound) (analytic_extension_continuity : continuous_analytic_bound) (matrix_action_continuity : analytic_uniformity_condition) (scaled_product_le_scaled_sq : intermediate_field_analyticity_of_translation) (connected_invariant_open_comparison : effective_fiber_hypotheses_of_bounds) (finite_differential_condition_8 : differential_independence_condition_5) (differential_independence_2 : prime_power_differential_independence_condition)
    (analytic_family_continuity : germ_subgroup_scalar_extension) (mon : analytic_regularity_4) : lattice_pair_integral_polynomial_condition :=
  have h_loc_7459 := tensor_valuation_bound u1 derivation_coordinate_eq_sum deriv_eq_sub_base_value
  mon derivation_coordinate_eq_sum h_loc_7459 (connected_invariant_open_comparison (eventually_det_norm_controls_sum u1 derivation_coordinate_eq_sum deriv_eq_sub_base_value h_loc_7459 (coordinate_ratio_bound u1 derivation_coordinate_eq_sum h_loc_7459)) hs
    (scaled_product_le_scaled_sq h_loc_7459 norm_continuity_condition (matrix_norm_estimate_1 u1 h_loc_7459 (shifted_commutator_sandwich_eq_zero u1 (mem_subfield_of_algebraic_sequence u1) translate_bound_of_nilpotent_ad))
      (analytic_continuity_20 (differential_extension_condition_holds polynomial_condition_7) (mul_106 differential_norm_bound) (analytic_family_condition_11 (analytic_criterion u1) (analytic_condition_after_extension (analytic_criterion u1) (polynomial_condition_after_extension (analytic_criterion u1))) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection ring_differentiability))) analytic_extension_continuity
      (matrix_action_continuity h_loc_7459 (analytic_continuity_13 (analytic_criterion u1))))) finite_differential_condition_8 differential_independence_2 analytic_family_continuity
end SiegelGeometry.holds_for_admissible_forms
