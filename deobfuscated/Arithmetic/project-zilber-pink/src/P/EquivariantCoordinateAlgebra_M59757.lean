import Mathlib
import P.AdjointGeneratingTriple_M64212
import P.AnalyticLocalSection_M21610
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def lattice_theta_summand (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def period_point_functional (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℂ) : ℂ := ∑' n, lattice_theta_summand τ y n
def lifted_complex_coordinate (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * lattice_theta_summand τ y n
def PolynomialExpressionBound (v : invariant_forms_submodule g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def analytic_form_condition_1 (F : invariant_forms_submodule g → ℂ) : Prop := AnalyticOnNhd ℂ F (weight_submonoid g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ weight_submonoid g, ∀ X : ℝ, 1 ≤ X → PolynomialExpressionBound v X → ‖F v‖ ≤ C * X ^ n
def characteristic_locus (M : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) : Set (invariant_forms_submodule g) :=
  {v ∈ weight_submonoid g | number_field_evaluation_estimate M (sym v) c₀ ≠ 0 ∧ exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0}
def invariant_form_coefficient (M : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) (v : invariant_forms_submodule g) (j : Option (FiniteRelationWitnesses g M)) : ℂ :=
  j.elim (number_field_evaluation_estimate M (sym v) c₀ ^ 4 ^ g / exists_bounded_eliminant_of_invariant_family M T (sym v)) (tangent_minor_cross_identity M c₀ (sym v))
def uniformization_independence_condition {M : ℕ} (U : siegel_uniformization_1 g (Option (FiniteRelationWitnesses g M))) (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) : Prop :=
  U.Γ = trace_span_of_paired_scalars g M ∧ U.Ω = characteristic_locus M c₀ T ∧ U.x = invariant_form_coefficient M c₀ T
variable {m : Type} [Fintype m]
structure SiegelDifferentialAlgebra (U : siegel_uniformization_1 g m) (f : right_index_finset g → m) (𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ)) : Prop where
  ana_103 : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  aev_100 : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v) → has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) φ
  exists_polynomial_relation_of_etale : ∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure Equ_100 (U : siegel_uniformization_1 g m) (𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ)) (v1 : invariant_forms_submodule g) (X : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g)
    (G : invariant_forms_submodule g → upper_half_plane_relation g ℂ) : Prop where
  mul_vec_mem_target : ∀ p q, (fun v => X p v q) ∈ 𝓜
  matrix_entry_mem : ∀ i j, (fun v => G v i j) ∈ 𝓜
  fderiv_action_apply : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (act_on_analytic_coordinates γ) v (X p v) = X p (act_on_analytic_coordinates γ v)
  modular_action_equivariance : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (act_on_analytic_coordinates γ v) = ε • (integral_matrix_over_ring ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def analytic_independence_condition : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def equivariant_analytic_independence_condition : Prop := ∀ g : ℕ, (∀ (τ : WittCoordinateLift g) (y : coordinate_linear_map_2 g → ℚ), exists_rational_intertwiner_of_weight_vanishing τ y = period_point_functional τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ weight_submonoid g, ∀ y : coordinate_linear_map_2 g → ℂ, AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => period_point_functional (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : invariant_forms_submodule g × (coordinate_linear_map_2 g → ℂ) => lifted_complex_coordinate (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (period_point_functional (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ lifted_complex_coordinate (sym v) y + (period_point_functional (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      lifted_complex_coordinate (sym v) (y + fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ t) = κ • (lifted_complex_coordinate (sym v) y - period_point_functional (sym v) y • t)
def analytic_independence_condition_10 : Prop := analytic_independence_condition → equivariant_analytic_independence_condition
def analytic_independence_condition_2 : Prop := ∀ (g : ℕ) (y : coordinate_linear_map_2 g → ℚ), analytic_form_condition_1 (fun v : invariant_forms_submodule g => exists_rational_intertwiner_of_weight_vanishing (sym v) y) ∧
  ∀ j, analytic_form_condition_1 fun v : invariant_forms_submodule g => lifted_complex_coordinate (sym v) (fun i => (y i : ℂ)) j
def analytic_family_independence_1 : Prop := equivariant_analytic_independence_condition → analytic_independence_condition_2
def analytic_vanishing_of_rat_points : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def analytic_independence_condition_14 : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (invariant_forms_submodule g → ℂ), (∀ F, F ∈ 𝓗 ↔ analytic_form_condition_1 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def analytic_span_condition_3 : Prop := continuous_derivative_bound_3 → analytic_independence_condition_14
def action_and_reduced_period_expression_bounds : Prop := ∀ g : ℕ, (∀ γ : GermExpressionBound g, ∃ C : ℝ, ∀ v ∈ weight_submonoid g, ∀ X : ℝ, 1 ≤ X → PolynomialExpressionBound v X → PolynomialExpressionBound (act_on_analytic_coordinates γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : WittCoordinateLift g, Med_100 c τ → PolynomialExpressionBound (scalar_tower_polynomial_comparison τ) (C * (1 + witt_lift_scale τ))
def analytic_relation_condition_1 : Prop := mutual_dependence_and_separation_1 → continuous_derivative_bound_3 → action_and_reduced_period_expression_bounds
def analytic_independence_hypothesis : Prop := ∀ (g L : ℕ) (τ : WittCoordinateLift g) (y k : coordinate_linear_map_2 g → ℤ), 0 < L →
  period_point_functional τ (fun i => (y i : ℂ) / L + 2 * L * k i) = period_point_functional τ (fun i => (y i : ℂ) / L) ∧
  lifted_complex_coordinate τ (fun i => (y i : ℂ) / L + 2 * L * k i) = lifted_complex_coordinate τ fun i => (y i : ℂ) / L
def lifted_coordinate_equivariance_up_to_scalar : Prop := ∀ (g : ℕ) (γ : GermExpressionBound g), congruent_at_prime 4 γ.1 1 → ∀ v ∈ weight_submonoid g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : coordinate_linear_map_2 g → ℂ,
  period_point_functional (sym v) y = κ * period_point_functional (sym (act_on_analytic_coordinates γ v)) (integral_matrix_over_ring ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ lifted_complex_coordinate (sym v) y = κ • lifted_complex_coordinate (sym (act_on_analytic_coordinates γ v)) (integral_matrix_over_ring ℂ γ *ᵥ y)
def analytic_basis_condition : Prop := height_condition → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → equivariant_analytic_independence_condition → analytic_vanishing_of_rat_points → lifted_coordinate_equivariance_up_to_scalar
def rational_coordinates_det_ne_zero : Prop := ∀ g : ℕ, ∀ v ∈ weight_submonoid g, (∃ y, exists_rational_intertwiner_of_weight_vanishing (sym v) y ≠ 0) →
  ∃ y : Fin g → coordinate_linear_map_2 g → ℚ, (of fun j a => lifted_complex_coordinate (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def analytic_rank_condition_3 : Prop := equivariant_analytic_independence_condition → analytic_vanishing_of_rat_points → rational_coordinates_det_ne_zero
def analytic_span_condition_2 : Prop := ∀ (g : ℕ) (y₀ : coordinate_linear_map_2 g → ℚ), ∀ v1 ∈ weight_submonoid g, exists_rational_intertwiner_of_weight_vanishing (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : invariant_forms_submodule g → WittCoordinateLift g), 0 < L₁ ∧
  (∀ i j, analytic_form_condition_1 fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : GermExpressionBound g, congruent_at_prime (2 * L₁) γ.1 1 ∨ congruent_at_prime (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ weight_submonoid g,
      exists_rational_intertwiner_of_weight_vanishing (sym v) y₀ • W (act_on_analytic_coordinates γ v) = (ε * exists_rational_intertwiner_of_weight_vanishing (sym (act_on_analytic_coordinates γ v)) y₀) • (den γ.1 (sym v) * W v)
def analytic_dependence_criterion : Prop := equivariant_analytic_independence_condition → analytic_independence_condition_2 → analytic_independence_hypothesis → lifted_coordinate_equivariance_up_to_scalar → rational_coordinates_det_ne_zero → analytic_span_condition_2
def analytic_span_condition_1 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ exi_130 g, ∀ c,
  number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * number_field_evaluation_estimate M τ c ^ (2 * n)
def analytic_independence_condition_12 : Prop := SiegelGeometry.binary_lie_comparison_property → analytic_span_condition_1
def lie_word_functional_list : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ c₀, ∀ v ∈ weight_submonoid g, number_field_evaluation_estimate M (sym v) c₀ ≠ 0 → ∃ f : right_index_finset g → FiniteRelationWitnesses g M,
  Function.Injective (fderiv ℂ (fun y p => tangent_minor_cross_identity M c₀ (sym y) (f p)) v)
def analytic_linear_relation_condition : Prop := mutual_dependence_and_separation_1 → analytic_independence_condition_2 → lie_word_functional_list
def lie_word_functionals : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : siegel_uniformization_1 g (Option (FiniteRelationWitnesses g M)), uniformization_independence_condition U c₀ T
def lie_word_functionals_of_exponents : Prop := SiegelGeometry.binary_lie_comparison_property → signed_level_compact_cover_criterion → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → continuous_derivative_bound_3 → analytic_independence_condition_2 → lie_word_functional_list → lie_word_functionals
def analytic_independence_condition_1 : Prop := ∀ g, ∀ τ ∈ exi_130 g, ∃ 𝔩 : Lie g, lie_subspace_compatible 𝔩 τ ∧ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ = exi_130 g ∧ dyadic_quadratic_valuation_bound 𝔩 τ ≤ Fintype.card (right_index_finset g)
def analytic_independence_criterion : Prop := complex_sequence_estimate → mutual_dependence_and_separation_1 → differential_independence_condition_5 → prime_power_differential_independence_condition → analytic_continuity_hypothesis_2 → analytic_independence_condition_1
def analytic_index_list_1 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (b : ℕ) (u : WittCoordinateLift g → ℂ) (c₀ : FiniteRelationWitnesses g M) (f : right_index_finset g → FiniteRelationWitnesses g M), InvariantPeriodFunction M b u →
  has_polynomial_relation_on {v ∈ weight_submonoid g | number_field_evaluation_estimate M (sym v) c₀ ≠ 0} (fun v p => tangent_minor_cross_identity M c₀ (sym v) (f p)) fun v => u (sym v) / number_field_evaluation_estimate M (sym v) c₀ ^ b
def analytic_index_list_of_independence : Prop := SiegelGeometry.binary_lie_comparison_property → local_section_differentiability_condition → analytic_independence_condition_1 → analytic_index_list_1
def valued_number_field_extension_property : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : invariant_forms_submodule g → ℂ), analytic_form_condition_1 F →
  (∀ γ ∈ trace_span_of_paired_scalars g M, ∀ v ∈ weight_submonoid g, ∀ s : ℂ, number_field_evaluation_estimate M (sym (act_on_analytic_coordinates γ v)) = s • number_field_evaluation_estimate M (sym v) → exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0 →
    F (act_on_analytic_coordinates γ v) = s ^ k * F v) → InvariantPeriodFunction M (k + 4 ^ g) fun τ => exists_bounded_eliminant_of_invariant_family M T τ * F (scalar_tower_polynomial_comparison τ)
def valued_extension_of_analytic_independence : Prop := SiegelGeometry.binary_lie_comparison_property → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → action_and_reduced_period_expression_bounds → valued_number_field_extension_property
def coordinate_algebra_analytic_independence : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : siegel_uniformization_1 g (Option (FiniteRelationWitnesses g M)), uniformization_independence_condition U c₀ T →
  ∀ f : right_index_finset g → FiniteRelationWitnesses g M, ∃ 𝓜, SiegelDifferentialAlgebra U (fun p => some (f p)) 𝓜 ∧ (∀ F, analytic_form_condition_1 F → F ∈ 𝓜) ∧
    (fun v => (number_field_evaluation_estimate M (sym v) c₀)⁻¹) ∈ 𝓜
def analytic_span_condition : Prop := SiegelGeometry.binary_lie_comparison_property → mutual_dependence_and_separation_1 → is_compatible_lie_extension → analytic_independence_condition_2 → analytic_independence_condition_14 → analytic_index_list_1 → valued_number_field_extension_property → coordinate_algebra_analytic_independence
def analytic_independence_condition_11 : Prop := ∀ (g : ℕ) (γ : GermExpressionBound g) (v z : invariant_forms_submodule g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (act_on_analytic_coordinates γ) v z) * den γ.1 (sym v) = sym z
def analytic_independence_of_valuation_continuity : Prop := dedekind_valuation_condition_1 → analytic_coordinate_action_laws → analytic_independence_condition_11
def uniformization_rank_condition : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (f : right_index_finset g → m) 𝓜, SiegelDifferentialAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : invariant_forms_submodule g → WittCoordinateLift g) (ι : invariant_forms_submodule g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (act_on_analytic_coordinates γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (act_on_analytic_coordinates γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, Equ_100 U 𝓜 v1 X G
def analytic_rank_condition_1 : Prop := dedekind_valuation_condition_1 → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → analytic_independence_condition_11 → uniformization_rank_condition
def uniformization_basis_condition : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (f : right_index_finset g → m) 𝓜, SiegelDifferentialAlgebra U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, Equ_100 U 𝓜 v1 X G →
    ∃ C : LocalSiegelChart U v1, C.f = f ∧ C.extended_automorphy_subgroup = G ∧ C.μ = 1
def analytic_basis_condition_1 : Prop := dedekind_valuation_condition_1 → analytic_coordinate_action_laws → is_compatible_lie_extension → uniformization_basis_condition
def cocharacter_continuation_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ c₀, ∀ v1 ∈ weight_submonoid g, number_field_evaluation_estimate M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : siegel_uniformization_1 g (Option (FiniteRelationWitnesses g L))) (C : LocalSiegelChart U v1) (f : right_index_finset g → FiniteRelationWitnesses g M), U.Ω ⊆ weight_submonoid g ∧
    ∀ v p, U.x v (C.f p) = tangent_minor_cross_identity M c₀ (sym v) (f p)
def continuous_chart_condition_2 : Prop := smoothness_condition → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → analytic_span_condition_2 → analytic_span_condition_1 → lie_word_functionals → lie_word_functional_list → coordinate_algebra_analytic_independence → uniformization_rank_condition → uniformization_basis_condition → cocharacter_continuation_condition
def admissible_forms_of_analytic_hypotheses : Prop := smoothness_condition → mutual_dependence_and_separation_1 → lie_commutator_closure_condition → AdjointGeneratingTriple → cocharacter_continuation_condition → analytic_invariant_coordinates_of_nonconstant → SiegelGeometry.holds_for_admissible_forms

theorem differential_reduction_of_height_and_smoothness (exists_independent_descent : height_condition) (field_tower_polynomial_criterion : smoothness_condition) (a2 : SiegelGeometry.binary_lie_comparison_property) (a7 : local_section_differentiability_condition) (loc : signed_level_compact_cover_criterion) (u1 : dedekind_valuation_condition_1) (derivation_coordinate_eq_sum : complex_sequence_estimate) (deriv_eq_sub_base_value : mutual_dependence_and_separation_1)
    (analytic_criterion : analytic_coordinate_action_laws) (tensor_valuation_bound : continuous_derivative_bound_3) (finite_differential_condition_8 : differential_independence_condition_5) (differential_independence_2 : prime_power_differential_independence_condition) (matrix_continuity_4 : analytic_continuity_hypothesis_2) (n0 : is_compatible_lie_extension) (analytic_norm_condition : analytic_independence_condition) (analytic_independence_2 : analytic_independence_condition_10) (analytic_independence_3 : analytic_family_independence_1)
    (finite_analytic_condition_3 : analytic_vanishing_of_rat_points) (analytic_independence : analytic_span_condition_3) (analytic_independence_1 : analytic_relation_condition_1) (analytic_independence_condition_9 : analytic_independence_hypothesis) (matrix_independence_2 : analytic_basis_condition) (analytic_frame_independence : analytic_rank_condition_3) (analytic_independence_condition_4 : analytic_dependence_criterion)
    (analytic_matrix_independence_1 : analytic_independence_condition_12) (ad_cube_apply_eq_ad_apply : analytic_linear_relation_condition) (dot_product_singleton_words : lie_word_functionals_of_exponents) (full : analytic_independence_criterion) (number_field_polynomial_data_2 : analytic_index_list_of_independence) (core_condition_22 : valued_extension_of_analytic_independence) (analytic_compatibility : analytic_span_condition)
    (h_arg_14525 : analytic_independence_of_valuation_continuity) (h_arg_10135 : analytic_rank_condition_1) (h_arg_4085 : analytic_basis_condition_1) (conn : continuous_chart_condition_2) : cocharacter_continuation_condition ∧ lie_word_functionals ∧ analytic_independence_condition_2 :=
  have b := analytic_independence_2 analytic_norm_condition
  have c := analytic_independence_3 b
  have h_loc_23591 := dot_product_singleton_words a2 loc deriv_eq_sub_base_value analytic_criterion tensor_valuation_bound c (ad_cube_apply_eq_ad_apply deriv_eq_sub_base_value c)
  ⟨conn field_tower_polynomial_criterion deriv_eq_sub_base_value analytic_criterion (analytic_independence_condition_4 b c analytic_independence_condition_9 (matrix_independence_2 exists_independent_descent deriv_eq_sub_base_value analytic_criterion b finite_analytic_condition_3) (analytic_frame_independence b finite_analytic_condition_3)) (analytic_matrix_independence_1 a2) h_loc_23591 (ad_cube_apply_eq_ad_apply deriv_eq_sub_base_value c)
    (analytic_compatibility a2 deriv_eq_sub_base_value n0 c (analytic_independence tensor_valuation_bound) (number_field_polynomial_data_2 a2 a7 (full derivation_coordinate_eq_sum deriv_eq_sub_base_value finite_differential_condition_8 differential_independence_2 matrix_continuity_4)) (core_condition_22 a2 deriv_eq_sub_base_value analytic_criterion (analytic_independence_1 deriv_eq_sub_base_value tensor_valuation_bound)))
    (h_arg_10135 u1 deriv_eq_sub_base_value analytic_criterion (h_arg_14525 u1 analytic_criterion)) (h_arg_4085 u1 analytic_criterion n0), h_loc_23591, c⟩
end SiegelGeometry.holds_for_admissible_forms
