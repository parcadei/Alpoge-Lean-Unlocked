import Mathlib
import P.ContainsSpecialLinear_M76433
import P.AnalyticCoordinateData_M41451
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {d : Type}
def polynomial_subfield_condition (K : Subfield ℂ) (P : Polynomial (MvPolynomial d ℂ)) : Prop := ∀ n, Over K (P.coeff n)
def complex_dependence_condition (K : Subfield ℂ) (a : d → ℂ) (y : ℂ) : Prop := ∃ P, P ≠ 0 ∧ polynomial_subfield_condition K P ∧ residue_weighted_subobject P a y = 0
def defined_over_at [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ψ : (d → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ a ∧ ∃ P, P ≠ 0 ∧ polynomial_subfield_condition K P ∧ ∀ᶠ w in 𝓝 a, residue_weighted_subobject P w (ψ w) = 0
def FinitelyGeneratedRelAlgClosedBase {n : Type} [Fintype d] (ω : d → (d → ℂ) → Matrix n n ℂ) (a : d → ℂ) (s : Finset d) (μ : d → s → (d → ℂ) → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 a, LinearIndependent ℂ (fun k : s => ω k.1 w) ∧ ∀ i, ω i w = ∑ k, μ i k w • ω k.1 w
structure SiegelChartData {G : ℕ} {m : Type} [Fintype m] [Fintype d] (U : siegel_uniformization_1 G m) (extended_automorphy_subgroup : invariant_forms_submodule G → upper_half_plane_relation G ℂ)
    (Q : BlockNormalFormConditions d (m ⊕ coordinate_linear_map_2 G × coordinate_linear_map_2 G)) (D : Set (d → ℂ)) (a : d → ℂ) (s : (d → ℂ) → invariant_forms_submodule G) (exists_congruent_lift_of_small_coordinates : (d → ℂ) → upper_half_plane_relation G ℂ)
    (A : upper_half_plane_relation G ℂ) : Prop where
  dom : IsOpen D ∧ Convex ℝ D ∧ a ∈ D
  ana_103 : AnalyticOnNhd ℂ s D ∧ matrix_analytic_on ℂ exists_congruent_lift_of_small_coordinates D
  exists_local_modular_solution : ∀ w ∈ D, Com_101 U Q w (s w, fun x : coordinate_linear_map_2 G × coordinate_linear_map_2 G => exists_congruent_lift_of_small_coordinates w x.1 x.2) ∧ (exists_congruent_lift_of_small_coordinates w).det ≠ 0
  one : A * exists_congruent_lift_of_small_coordinates a = extended_automorphy_subgroup (s a)
end

def analytic_continuation_condition : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (conjugate_point_condition G d e)) Γ
  (L : (e → ℂ) ≃L[ℂ] (e → ℂ)), InvariantPrincipalOpenData h S Γ → InvariantPrincipalOpenData h ((fun p : conjugate_point_condition G d e => (p.1, p.2.1, L p.2.2)) '' S) Γ
def number_field_polynomial_height_condition_6 : Prop := ∀ (g r : ℕ) (m d : Type) [Fintype m] [Fintype d] [DecidableEq d] (U : siegel_uniformization_1 (g + r) m) v1
  (C : LocalSiegelChart U v1) Q (D : Set (d → ℂ)) a s exists_congruent_lift_of_small_coordinates A, SiegelDomainConditions U → Full_1 U C → SiegelChartData U C.extended_automorphy_subgroup Q D a s exists_congruent_lift_of_small_coordinates A →
    let c := fun w => A * exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹
    let H := Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)
    LieGeneratingWeights c a → is_matrix_lie_algebra H → (∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ H) →
    ∃ (S : Set (conjugate_point_condition (g + r) d (coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r)))) (Γ : Subgroup (GermExpressionBound (g + r))) (𝔩 : Lie (g + r)) (𝔫 : Lie g),
      ConnectedInvariantPrincipalOpen Q.h S Γ ∧ LieSubspaceCompatibility ((fun p => sym p.2.1) '' S) Γ 𝔩 𝔫 ∧
      (∀ w ∈ D, (w, s w, fun x : coordinate_linear_map_2 (g + r) × coordinate_linear_map_2 (g + r) => (A * exists_congruent_lift_of_small_coordinates w) x.1 x.2) ∈ S) ∧
      ∀ E : Submodule ℂ (WittCoordinateLift (g + r)), (∀ x ∈ H, ev (sym (s a)) x ∈ E) → is_admissible_matrix.dyadic_quadratic_valuation_bound 𝔩 (sym (s a)) ≤ Module.finrank ℂ E
def polynomial_height_from_coefficient_norm : Prop := dedekind_valuation_condition_1 → SiegelGeometry.holds_for_admissible_forms.exists_dvd_of_box_dimension → SiegelGeometry.holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws → differential_field_condition_11 → SiegelGeometry.holds_for_admissible_forms.adjoint_mem_and_neg_eigenvalue → analytic_continuation_condition → continuous_differential_condition → theta_level_analytic_continuity_condition → valuation_extension_hypothesis_5 → subgroup_condition_on_adjugate_det_image → upper_half_plane_of_theta_level → padic_subfield_on_span_of_upper_half_plane → polynomial_filtration_condition_2 → number_field_polynomial_height_condition_6
def analytic_extension_condition_68 : Prop := exists_symplectic_action_with_shift → exists_local_siegel_curve_relations → local_period_chart_of_vacuum_relations → analytic_section_of_local_period_chart → analytic_growth_condition_3 → local_section_continuity_condition → SiegelGeometry.holds_for_admissible_forms.vector_submodule_of_matrix → restricted_power_series_error_bound → analytic_polynomial_hypothesis_7 → annihilator_analytic_extension_condition → analytic_continuity_condition_56 → analytic_derivative_condition_12 → number_field_polynomial_height_condition_6 → submodule_matrix_condition_1
def analytic_continuity_condition_12 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (Q : BlockNormalFormConditions (Fin n) (m ⊕ Empty))
    (S : Set (conjugate_point_condition G (Fin n) Empty)) (Γ : Subgroup (GermExpressionBound G)), Γ ≤ U.Γ ∧ InvariantPrincipalOpenData Q.h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, Com_101 U Q p.1 p.2 ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) Q.h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def differential_and_entire_terms_of_lift : Prop := analytic_comparison_property → symplectic_action_continuity_condition → SiegelGeometry.holds_for_admissible_forms.exists_dvd_of_box_dimension → SiegelGeometry.holds_for_admissible_forms.automorphic_period_and_dual_lattice_laws → differential_subfield_condition → constraint_indicator_product → binary_cubic_value_1 → dedekind_weierstrass_of_integrality → analytic_continuity_condition_12
def analytic_comparison_condition_5 : Prop := analytic_number_field_condition_1 → analytic_continuity_condition_1 → admissible_weight → intermediate_field_matrix_condition_8 → analytic_coordinate_action_laws → analytic_differential_condition_12 → siegel_domain_cover_and_ideal_condition → continuous_differential_condition → analytic_continuity_condition_12 → theta_level_analytic_continuity_condition → complex_analytic_condition → matrix_submodule_condition_1

def analytic_continuation_condition_31 : Prop := admissible_weight → is_compatible_lie_extension → analytic_derivative_criterion → analytic_differential_condition_12 → coordinate_lift_compatibility → siegel_domain_cover_and_ideal_condition → analytic_extension_condition_21 → differential_family_condition_1 → analytic_derivative_condition_77 → analytic_zero_locus_closedness

def absolute_value_condition_2 : Prop := ∀ (d ι : Type) [Fintype ι] (K : Subfield ℂ) (P : ι → Polynomial (MvPolynomial d ℂ)),
  (∀ j, P j ≠ 0 ∧ polynomial_subfield_condition K (P j)) → ∃ Q : BlockNormalFormConditions d ι, Over K Q.h ∧ ∀ j, polynomial_subfield_condition K (Q.P j) ∧ (∃ n, 0 < n ∧ P j ∣ Q.P j ^ n) ∧
    ∃ u v, polynomial_subfield_condition K u ∧ polynomial_subfield_condition K v ∧ u * Q.P j + v * Polynomial.derivative (Q.P j) = Polynomial.C Q.h
def analytic_continuity_condition_10 : Prop := ∀ (d : Type) [Fintype d] [DecidableEq d] (K : Subfield ℂ) (a : d → ℂ), AlgebraicIndependent K a →
  ∃ 𝒩 : Subring ((d → ℂ) → ℂ), (∀ ψ, ψ ∈ 𝒩 ↔ defined_over_at K a ψ) ∧ (∀ t ∈ K, (fun _ => t) ∈ 𝒩) ∧ (∀ i, (fun w => w i) ∈ 𝒩) ∧
    ∀ ψ ∈ 𝒩, (∀ i, (fun w => fderiv ℂ ψ w (Pi.single i 1)) ∈ 𝒩) ∧ (ψ a ≠ 0 → (fun w => (ψ w)⁻¹) ∈ 𝒩) ∧
      (ψ a = 0 → ∀ᶠ w in 𝓝 a, ψ w = 0) ∧
      ∀ D : Derivation ℚ ℂ ℂ, (∀ t ∈ K, D t = 0) → D (ψ a) = fderiv ℂ ψ a fun i => D (a i)
def analytic_continuity_condition_29 : Prop := absolute_value_condition_2 → analytic_continuity_condition_10
def continuous_analytic_hypothesis : Prop := ∀ (ι₁ ι₂ κ : Type) [Fintype ι₁] [Fintype ι₂] [Fintype κ] (K : Subfield ℂ) (x₁ : ι₁ → ℂ) (x₂ : ι₂ → ℂ)
  (y : κ → ℂ), ∃ (n₁ n₂ : ℕ) (a : Fin n₁ ⊕ Fin n₂ → ℂ), AlgebraicIndependent K a ∧ n₁ ≤ complex_coordinate_degree_over_subfield K x₁ + complex_coordinate_degree_over_subfield K x₂ ∧
    (∀ t, IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range x₁ ∪ Set.range x₂)) t → complex_dependence_condition K (a ∘ .inl) t) ∧ ∀ k, complex_dependence_condition K a (y k)
def algebraic_value_of_local_polynomial_relation : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : (κ → ℂ) → κ → ℂ) (φ : (κ → ℂ) → ℂ) (v : κ → ℂ)
  (P : Polynomial (MvPolynomial κ ℂ)), AnalyticAt ℂ x v → Function.Injective (fderiv ℂ x v) → ContinuousAt φ v → P ≠ 0 →
    polynomial_subfield_condition K P → (∀ᶠ y in 𝓝 v, residue_weighted_subobject P (x y) (φ y) = 0) → IsAlgebraic ↥(K ⊔ Subfield.closure (Set.range (x v))) (φ v)
def analytic_continuation_condition_34 : Prop := analytic_local_inverse_criterion → algebraic_value_of_local_polynomial_relation
def analytic_local_inverse_of_injective_fderiv : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) (f : right_index_finset G → m), FilteredValuationUnit U → ∀ v ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → ∃ ψ : invariant_forms_submodule G → invariant_forms_submodule G, AnalyticAt ℂ ψ (U.x v ∘ f) ∧
    ψ (U.x v ∘ f) = v ∧ ∀ᶠ z in 𝓝 (U.x v), z ∈ U.x '' U.Ω → U.x (ψ (z ∘ f)) = z
def analytic_family_condition_3 : Prop := analytic_coordinate_action_laws → analytic_local_inverse_criterion → analytic_local_inverse_of_injective_fderiv
def regular_function_field_of_defined_over : Prop := ∀ (d n : Type) [Fintype d] [Fintype n] (K : Subfield ℂ) (a : d → ℂ) (ω : d → (d → ℂ) → Matrix n n ℂ),
  AlgebraicIndependent K a → (∀ i p q, defined_over_at K a fun w => ω i w p q) → ∃ s μ, FinitelyGeneratedRelAlgClosedBase ω a s μ ∧ ∀ i k, defined_over_at K a (μ i k)
def analytic_growth_of_continuity : Prop := analytic_continuity_condition_10 → regular_function_field_of_defined_over
def witt_subring : Prop := ∀ (d ι : Type) [Fintype d] (K : Subfield ℂ) (a : d → ℂ) (ξ : ι → (d → ℂ) → d → ℂ),
  AlgebraicIndependent K a → (∀ l i, defined_over_at K a fun w => ξ l w i) →
    (∀ ψ, defined_over_at K a ψ → (∀ l, fderiv ℂ ψ a (ξ l a) = 0) → ψ a ∈ K) → ∀ ψ, AnalyticAt ℂ ψ a → (∃ D ∈ 𝓝 a, analytic_on_domain D ψ) →
      (∀ l, ∀ᶠ w in 𝓝 a, fderiv ℂ ψ w (ξ l w) = 0) → ∀ᶠ w in 𝓝 a, ψ w = ψ a
def witt_subring_of_continuity : Prop := analytic_continuity_condition_10 → witt_subring
def analytic_continuity_criterion : Prop := ∀ (d n ι : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (K : Subfield ℂ) (a : d → ℂ)
  (c : (d → ℂ) → Matrix n n ℂ) (D : ι → Derivation ℚ ℂ ℂ) s μ, AlgebraicIndependent K a → (∀ t, t ∈ K ↔ ∀ j, D j t = 0) →
    matrix_analytic_on ℂ c {a} → (c a).det ≠ 0 → FinitelyGeneratedRelAlgClosedBase (exists_integral_adjoint_separator c) a s μ → (∀ i k, defined_over_at K a (μ i k)) →
    (∀ j, matrix_directional_derivative ℂ c a (fun i => D j (a i)) = 0) → LieGeneratingWeights c a
def continuous_measure_condition_8 : Prop := dedekind_valuation_condition_1 → analytic_continuity_condition_10 → witt_subring → analytic_continuity_criterion
def has_sum_coeff_and_polyradius_norm_le : Prop := ∀ (d n : Type) [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
  (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) a s μ, IsOpen D → IsPreconnected D → a ∈ D → matrix_analytic_on ℂ c D →
    (∀ w ∈ D, (c w).det ≠ 0) → (∀ i p q, ∃ D' ∈ 𝓝 a, analytic_on_domain D' fun w => exists_integral_adjoint_separator c i w p q) → FinitelyGeneratedRelAlgClosedBase (exists_integral_adjoint_separator c) a s μ →
    (∀ i k, AnalyticAt ℂ (μ i k) a) → LieGeneratingWeights c a → is_matrix_lie_algebra (Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)) ∧
      ∀ w ∈ D, ∀ j, exists_integral_adjoint_separator c j w ∈ Submodule.span ℂ (Set.range fun i => exists_integral_adjoint_separator c i a)
def local_analytic_condition_3 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → is_compatible_lie_extension → section_derivative_polynomial_condition → has_sum_coeff_and_polyradius_norm_le
def eval_conjugate_eq_zero_of_eval_eq_zero : Prop := ∀ G : ℕ, (∀ (d1 d2 : Type) [Fintype d1] [Fintype d2] (z : ℕ) (τ : WittCoordinateLift G) (ω : d1 ⊕ d2 → upper_half_plane_relation G ℂ)
    (t : Fin z → d1 ⊕ d2 → ℂ), (∀ i, ev τ (ω (.inr i)) = 0) → (∀ j, ∑ i, t j i • ω i = 0) →
    LinearIndependent ℂ (fun j => t j ∘ Sum.inl) → ∃ E : Submodule ℂ (WittCoordinateLift G), Module.finrank ℂ E + z ≤ Fintype.card d1 ∧
      ∀ b ∈ Submodule.span ℂ (Set.range ω), ev τ b ∈ E) ∧
  ∀ (σ τ : WittCoordinateLift G) (A y x : upper_half_plane_relation G ℂ), (A * y).det ≠ 0 → y.toBlocks₁₂ = σ * y.toBlocks₂₂ →
    (A * y).toBlocks₁₂ = τ * (A * y).toBlocks₂₂ → ev σ x = 0 → ev τ (A * x * A⁻¹) = 0
def analytic_regularity_hypothesis_1 : Prop := ∀ (G : ℕ) (m d1 d2 : Type) [Fintype m] [Fintype d1] [Fintype d2] [DecidableEq d1] [DecidableEq d2]
  (U : siegel_uniformization_1 G m) v1 (C : LocalSiegelChart U v1) (K : Subfield ℂ) (𝒢 : Set (MvPolynomial m ℂ)) (a : d1 ⊕ d2 → ℂ) (σ : invariant_forms_submodule G)
  (y : upper_half_plane_relation G ℂ), ∀ v ∈ U.Ω, FilteredValuationUnit U → Full_1 U C → 𝒢.Finite → (∀ P ∈ 𝒢, Over K P) → uniformization_ideal_condition U (Ideal.span 𝒢) →
    AlgebraicIndependent K a → (∀ p, complex_dependence_condition K (a ∘ .inl) (σ p)) → (∀ j, complex_dependence_condition K (a ∘ .inl) (U.x v j)) →
    (∀ i j, complex_dependence_condition K a (y i j)) → y.det ≠ 0 → y.toBlocks₁₂ = sym σ * y.toBlocks₂₂ →
    ∃ Q D s exists_congruent_lift_of_small_coordinates, SiegelChartData U C.extended_automorphy_subgroup Q D a s exists_congruent_lift_of_small_coordinates (C.extended_automorphy_subgroup v * y⁻¹) ∧ s a = v ∧ exists_congruent_lift_of_small_coordinates a = y ∧ (∀ j, polynomial_subfield_condition K (Q.P j)) ∧
      (∀ j, defined_over_at K a fun w => U.x (s w) j) ∧ (∀ z, (∀ i, z (.inl i) = 0) → fderiv ℂ s a z = 0) ∧
      (∀ i p q, defined_over_at K a fun w => exists_integral_adjoint_separator (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) i w p q) ∧
      (∀ i, ev (sym σ) (exists_integral_adjoint_separator (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) (.inr i) a) = 0) ∧
      ∀ δ : Derivation ℚ ℂ ℂ, (∀ t ∈ K, δ t = 0) → y.map δ = y * ∑ k, δ (U.x v (C.f k)) • C.B k v →
        matrix_directional_derivative ℂ (fun w => exists_congruent_lift_of_small_coordinates w * (C.extended_automorphy_subgroup (s w))⁻¹) a (fun i => δ (a i)) = 0
def local_analytic_condition_2 : Prop := dedekind_valuation_condition_1 → matrix_inv_and_det_derivative_formulas → SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup → dedekind_model_condition_3 → restricted_power_series_error_bound → absolute_value_condition_2 → analytic_continuity_condition_10 → analytic_local_inverse_of_injective_fderiv → analytic_regularity_hypothesis_1
def analytic_continuation_condition_22 : Prop := nondegenerate_matrix_conditions → continuous_polynomial_condition_36 → matrix_translation_half_bound → analytic_continuity_condition_1 → analytic_continuity_condition_11 → annihilator_analytic_extension_condition → annihilator_continuity_condition → dedekind_ideal_property → analytic_number_field_condition_1 → admissible_weight → is_compatible_lie_extension → analytic_continuity_condition_56 → dedekind_arithmetic_condition_68 → complex_analytic_condition → analytic_derivative_condition_12 → number_field_polynomial_height_condition_6 →
  analytic_continuity_condition_10 → continuous_analytic_hypothesis → algebraic_value_of_local_polynomial_relation → regular_function_field_of_defined_over → analytic_continuity_criterion → has_sum_coeff_and_polyradius_norm_le → eval_conjugate_eq_zero_of_eval_eq_zero → analytic_regularity_hypothesis_1 → finite_analytic_coordinate_cover

end is_admissible_matrix.holds_for_admissible_forms
