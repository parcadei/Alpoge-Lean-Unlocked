import Mathlib
import P.ThetaLevelHypotheses_M67464
import P.PolynomialAtlasHypotheses_M88753
import P.AnalyticCriterionOfFieldTower_M84265
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {G g r : ℕ} {m : Type} [Fintype m]
def differential_terms (U : siegel_uniformization_1 G m) (β : ℂ → invariant_forms_submodule G) : Prop := AnalyticOnNhd ℂ β matrix_point_compatibility ∧ Set.MapsTo β matrix_point_compatibility U.Ω ∧
  ∃ C : ℝ, ∀ u ∈ matrix_point_compatibility, ‖U.x (β u)‖ ≤ C * Real.exp (C * u.im)
def SublatticeShiftAndTailConditions (U : siegel_uniformization_1 G m) (φ : invariant_forms_submodule G → ℂ) : Prop := ∀ β, differential_terms U β → entire_function_condition fun u => φ (β u)
def uniformization_ideal_condition (U : siegel_uniformization_1 G m) (P : Ideal (MvPolynomial m ℂ)) : Prop := P.IsPrime ∧ MvPolynomial.zeroLocus ℂ P = U.x '' U.Ω
def FilteredValuationUnit (U : siegel_uniformization_1 G m) : Prop := ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ U.Γ, v' = act_on_analytic_coordinates γ v
structure SiegelDomainConditions (U : siegel_uniformization_1 (g + r) m) : Prop where
  admissible_on_group : ∀ γ ∈ U.Γ, laurent_series_compatible γ ∧ (congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) 1 ∨ congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) (-1))
  mem : ∀ v ∈ U.Ω, sym v ∈ theta_coordinate_value_pow_four_transform g r
  scaled_span_pow_mul_mem : ∃ C : ℝ, ∀ v ∈ U.Ω, ∀ i j, |(is_semisimple_ad_of_commuting (sym v) i j).im| ≤ C * Real.log (2 + ‖U.x v‖)
  sep : FilteredValuationUnit U
  conn : IsPreconnected U.Ω
structure Full_1 (U : siegel_uniformization_1 G m) {v1 : invariant_forms_submodule G} (C : LocalSiegelChart U v1) : Prop where
  all : C.W = U.Ω ∧ C.μ = 1
  sign : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (act_on_analytic_coordinates γ v) = ε • (integral_matrix_over_ring ℂ γ * C.extended_automorphy_subgroup v)
  inertia_action_of_finite_order : ∀ i j, SublatticeShiftAndTailConditions U fun v => C.extended_automorphy_subgroup v i j
  scalar_tower_polynomial_comparison : ∀ k i j, ∃ n, ∀ v ∈ U.Ω, C.B k v i j = U.x v n
def commutator_eq_pairing_smul (g r : ℕ) : Set (invariant_forms_submodule (g + r)) := {v | sym v ∈ theta_coordinate_value_pow_four_transform g r}
def invariant_form_bound (v : invariant_forms_submodule (g + r)) (X : ℝ) : Prop := SiegelGeometry.holds_for_admissible_forms.PolynomialExpressionBound (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) X ∧ (∀ p, ‖v p‖ ≤ X) ∧
  ∀ i j, Real.exp |(is_semisimple_ad_of_commuting (sym v) i j).im| ≤ X
def analytic_form_condition (F : invariant_forms_submodule (g + r) → ℂ) : Prop := AnalyticOnNhd ℂ F (commutator_eq_pairing_smul g r) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ commutator_eq_pairing_smul g r, ∀ X : ℝ, 1 ≤ X → invariant_form_bound v X → ‖F v‖ ≤ C * X ^ n
def coordinate_locus {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ) : Set A := {T ∈ X | ∏ k ∈ 𝒰, θ T k ≠ 0}
def coe_div_eq_coeff_div {A κ : Type} (θ : A → κ → ℂ) (c₀ : κ) (𝒰 : Finset κ) (T : A) (j : Option κ) : ℂ :=
  j.elim (θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k) (F.exists_intermediate_field_with_indep_generators θ c₀ T)
def ContainsSpecialLinear_1 {M : ℕ} (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) (𝒰 : Finset (is_admissible_complex_matrix g r M)) : Prop :=
  (∃ T ∈ 𝒯, ∀ c ∈ T, (none, c) ∈ 𝒰) ∧ ∀ o, ∃ c, (o, c) ∈ 𝒰
def admissible_matrix_cover {M : ℕ} (U : siegel_uniformization_1 (g + r) (Option (is_admissible_complex_matrix g r M))) (c₀ : is_admissible_complex_matrix g r M) (𝒰 : Finset (is_admissible_complex_matrix g r M)) : Prop :=
  U.Γ = iterated_ratio_analytic_criterion g r M ∧ U.Ω = sym ⁻¹' coordinate_locus (theta_coordinate_value_pow_four_transform g r) (co M) 𝒰 ∧ U.x = fun v => coe_div_eq_coeff_div (co M) c₀ 𝒰 (sym v)
structure HomogeneousConePresentation (g r M L : ℕ) (c₀ : is_admissible_complex_matrix g r M) where
  n : ℕ
  U : siegel_uniformization_1 (g + r) (Fin n)
  v1 : invariant_forms_submodule (g + r)
  C : LocalSiegelChart U v1
  P : Ideal (MvPolynomial (Fin n) ℂ)
  ι : is_admissible_complex_matrix g r M → Fin n
  mu : SiegelDomainConditions U
  full : Full_1 U C
  analytic_coordinates_of_injective_deriv : uniformization_ideal_condition U P
  recursive_weight_bound : U.Γ = iterated_ratio_analytic_criterion g r L
  rat : ∀ v ∈ U.Ω, co M (sym v) c₀ ≠ 0 ∧ ∀ k, U.x v (ι k) = F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym v) k
  cf : ∀ p, ∃ k, C.f p = ι k
end

def continuous_differential_condition : Prop := ∀ (G : ℕ) (m d e : Type) [Fintype m] [Fintype d] [Fintype e] (U : siegel_uniformization_1 G m) (Q : BlockNormalFormConditions d (m ⊕ e))
  (S : Set (conjugate_point_condition G d e)) β, (∀ p ∈ S, Com_101 U Q p.1 p.2) → Lift Q.h S β →
    differential_terms U (fun u => (β u).2.1) ∧ ∀ j, entire_function_condition fun u => (β u).2.2 j
def special_linear_derivative_condition : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (f : (κ → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  AnalyticOnNhd ℂ f D → IsPreconnected {v ∈ D | f v ≠ 0}
def analytic_differential_condition_12 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (𝒰 : Finset κ), ∀ c₀ ∈ 𝒰,
  (∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.exists_valuation_comparison_family θ, ∀ T ∈ X,
    (Φ T ≠ 0 ↔ T ∈ coordinate_locus X θ 𝒰 ∧ MvPolynomial.eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f ≠ 0)) ∧
  ((∀ x : κ → ℂ, ∏ k ∈ 𝒰, x k ≠ 0 → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
      (∀ T ∈ X, MvPolynomial.eval (θ T) P = 0) → MvPolynomial.eval x P = 0) → ∃ T ∈ X, HomogeneousEliminationData (θ T) x) →
    ∀ W, F.matrix_domain_condition X (F.exists_valuation_comparison_family θ) W → (W ∩ coordinate_locus X θ 𝒰).Nonempty → ∃ P : Ideal (MvPolynomial (Option κ) ℂ), P.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P ⊆ coe_div_eq_coeff_div θ c₀ 𝒰 '' coordinate_locus X θ 𝒰 ∧
      ∀ T ∈ coordinate_locus X θ 𝒰, (coe_div_eq_coeff_div θ c₀ 𝒰 T ∈ MvPolynomial.zeroLocus ℂ P ↔ T ∈ W))
def coordinate_lift_compatibility : Prop := ∀ g r : ℕ, IsOpen (commutator_eq_pairing_smul g r) ∧ Convex ℝ (commutator_eq_pairing_smul g r) ∧ ∃ 𝓗 : Subalgebra ℂ (invariant_forms_submodule (g + r) → ℂ),
  (∀ F, F ∈ 𝓗 ↔ analytic_form_condition F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧ (∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗) ∧
    (∀ M k, (fun v => co M (sym v) k) ∈ 𝓗) ∧ ∀ F : invariant_forms_submodule g → ℂ, analytic_form_condition_1 F → (fun v => F (scalar_tower_polynomial_comparison (local_component_lifting (sym v)))) ∈ 𝓗
def analytic_extension_condition_24 : Prop := continuous_derivative_bound_3 → is_admissible_matrix.vector_submodule_of_matrix → coordinate_lift_compatibility
def siegel_domain_cover_and_ideal_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → (∀ c₀, ∀ v ∈ commutator_eq_pairing_smul g r, co M (sym v) c₀ ≠ 0 → ∃ f : right_index_finset (g + r) → is_admissible_complex_matrix g r M,
    Function.Injective (fderiv ℂ (fun y p => F.exists_intermediate_field_with_indep_generators (co M) c₀ (sym y) (f p)) v)) ∧
  ∀ 𝒰, ContainsSpecialLinear_1 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∃ U : siegel_uniformization_1 (g + r) (Option (is_admissible_complex_matrix g r M)), admissible_matrix_cover U c₀ 𝒰 ∧ SiegelDomainConditions U ∧ (U.Ω.Nonempty → ∃ P, uniformization_ideal_condition U P)
def analytic_derivative_condition_45 : Prop := nondegenerate_matrix_conditions → matrix_translation_half_bound → exists_action_period_matrix_bound → upper_half_plane_action_laws → analytic_continuity_condition_1 → analytic_coordinate_action_laws → admissible_weight → intermediate_field_matrix_condition_8 → special_linear_derivative_condition → analytic_differential_condition_12 → coordinate_lift_compatibility → siegel_domain_cover_and_ideal_condition
def analytic_differential_condition_19 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∃ (C : ℝ) (n : ℕ), ∀ v ∈ weight_submonoid g, ∀ X : ℝ, 1 ≤ X → SiegelGeometry.holds_for_admissible_forms.PolynomialExpressionBound v X →
  ‖number_field_evaluation_estimate M (sym v)‖⁻¹ ≤ C * X ^ n
def analytic_composition_condition_4 : Prop := SiegelGeometry.binary_lie_comparison_property → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → analytic_differential_condition_19
def number_field_prime_condition_58 : Prop := ∀ (g r : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 (g + r) m), SiegelDomainConditions U → ∀ β, differential_terms U β →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → invariant_form_bound (β u) (C * Real.exp (C * u.im))
def analytic_inverse_condition : Prop := exists_action_period_matrix_bound → analytic_differential_condition_52 → number_field_prime_condition_58
def analytic_extension_condition_21 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) P (f : right_index_finset G → m), uniformization_ideal_condition U P → IsPreconnected U.Ω →
  (∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) ∧
  ∀ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ φ, AnalyticOnNhd ℂ φ U.Ω →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (act_on_analytic_coordinates γ v) = φ v) → SublatticeShiftAndTailConditions U φ → has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) φ
def analytic_local_bound : Prop := analytic_comparison_property → symplectic_action_continuity_condition → analytic_local_inverse_criterion → SiegelGeometry.holds_for_admissible_forms.exists_dvd_of_box_dimension → constraint_indicator_product → joint_observable_filtration → binary_cubic_value_1 → continuous_differential_condition → analytic_differentiation_hypothesis → analytic_extension_condition_21
def analytic_family_condition_8 : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ 𝒰, ContainsSpecialLinear_1 𝒯 𝒰 → ∀ c₀ ∈ 𝒰, ∀ U : siegel_uniformization_1 (g + r) (Option (is_admissible_complex_matrix g r M)),
  admissible_matrix_cover U c₀ 𝒰 → SiegelDomainConditions U → ∃ 𝓜 : Subalgebra ℂ (invariant_forms_submodule (g + r) → ℂ), (∀ F, analytic_form_condition F → F ∈ 𝓜) ∧
    (∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜) ∧ (∀ φ ∈ 𝓜, SublatticeShiftAndTailConditions U φ ∧ IsPreconnected {v ∈ U.Ω | φ v ≠ 0}) ∧
    ∀ P (f : right_index_finset (g + r) → is_admissible_complex_matrix g r M), uniformization_ideal_condition U P → (∃ v1 ∈ U.Ω, Function.Injective
      (fderiv ℂ (fun y p => U.x y (some (f p))) v1)) → SiegelDifferentialAlgebra U (fun p => some (f p)) 𝓜
def analytic_continuation_condition_19 : Prop := is_admissible_matrix.vector_submodule_of_matrix → special_linear_derivative_condition → coordinate_lift_compatibility → analytic_differential_condition_19 → number_field_prime_condition_58 → analytic_extension_condition_21 → analytic_family_condition_8
def lifted_coordinate_det_and_transformation : Prop := ∀ g M, 0 < M → 2 ∣ M → (∀ v ∈ weight_submonoid g, ∃ y : Fin g → FiniteRelationWitnesses g M,
    (of fun j a => lifted_complex_coordinate (sym v) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0) ∧
  ∀ (γ : GermExpressionBound g) (ε : ℤ), ε = 1 ∨ ε = -1 → congruent_at_prime (2 * M ^ 2) γ.1 (ε • 1) → ∀ v ∈ weight_submonoid g, ∀ c₀ c : FiniteRelationWitnesses g M,
    number_field_evaluation_estimate M (sym v) c₀ • lifted_complex_coordinate (sym (act_on_analytic_coordinates γ v)) (fun i => ((c i : ℕ) : ℂ) / M) =
      (ε * number_field_evaluation_estimate M (sym (act_on_analytic_coordinates γ v)) c₀) • (den γ.1 (sym v) *ᵥ lifted_complex_coordinate (sym v) fun i => ((c i : ℕ) : ℂ) / M)
def differential_rank_condition_2 : Prop := analytic_continuation_hypothesis_1 → equivariant_analytic_independence_condition → analytic_independence_hypothesis → lifted_coordinate_equivariance_up_to_scalar → lifted_coordinate_det_and_transformation
def AffineLieDomainMap {g r : ℕ} (M : ℕ) (c₀ : FiniteRelationWitnesses g M) (y : Fin g → FiniteRelationWitnesses g M) (c : Fin r → FiniteRelationWitnesses g M) (v : invariant_forms_submodule (g + r)) : WittCoordinateLift (g + r) :=
  of fun a => Fin.addCases
    (fun b => Fin.addCases (fun j => lifted_complex_coordinate (local_component_lifting (sym v)) (fun i => ((y b i : ℕ) : ℂ) / M) j / number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀)
      (fun _ => 0) a)
    fun i => fderiv ℂ (fun x => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym x) (some ⟨(i, i), le_rfl⟩, c i)) v
      (scalar_tower_polynomial_comparison (single a (Fin.natAdd g i) 1 + single (Fin.natAdd g i) a 1))
def analytic_differentiability_hypothesis_1 : Prop := ∀ g r M L c 𝒯, Num_100 g L c 𝒯 → 0 < M → 2 ∣ M → M ^ 2 ∣ L → ∀ c₀ y (k : Fin r → FiniteRelationWitnesses g M),
  (∀ γ ∈ iterated_ratio_analytic_criterion g r L, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ commutator_eq_pairing_smul g r, number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀ ≠ 0 →
    AffineLieDomainMap M c₀ y k (act_on_analytic_coordinates γ v) = ε • (den γ.1 (sym v) * AffineLieDomainMap M c₀ y k v)) ∧
  (∀ v ∈ commutator_eq_pairing_smul g r, number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀ ≠ 0 → (∀ i, co M (sym v) (some ⟨(i, i), le_rfl⟩, k i) ≠ 0) →
    (of fun j a => lifted_complex_coordinate (local_component_lifting (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j).det ≠ 0 → (AffineLieDomainMap M c₀ y k v).det ≠ 0) ∧
  ∃ n, 0 < n ∧ ∀ γ ∈ iterated_ratio_analytic_criterion g r L, ∀ v ∈ commutator_eq_pairing_smul g r,
    number_field_evaluation_estimate M (local_component_lifting (sym (act_on_analytic_coordinates γ v))) c₀ ^ (2 * n) = (den γ.1 (sym v)).det ^ n * number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀ ^ (2 * n)
def analytic_coordinate_condition_11 : Prop := nondegenerate_matrix_conditions → matrix_translation_half_bound → exists_action_period_matrix_bound → analytic_coordinate_action_laws → analytic_independence_condition_11 → is_admissible_matrix.vector_submodule_of_matrix → admissible_weight → coordinate_lift_compatibility → lifted_coordinate_det_and_transformation → analytic_differentiability_hypothesis_1
def invariant_form_derivative_condition : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) (f : right_index_finset G → m) 𝓜, SiegelDifferentialAlgebra U f 𝓜 →
  ∀ (W : invariant_forms_submodule G → WittCoordinateLift G) (ι : invariant_forms_submodule G → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (act_on_analytic_coordinates γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (act_on_analytic_coordinates γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ δ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ (act_on_analytic_coordinates γ v) = δ v) ∧ (∀ v ∈ U.Ω, (W v).det ≠ 0 → ι v ≠ 0 →
      Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v) → δ v ≠ 0) ∧
      ∀ v1 ∈ U.Ω, δ v1 ≠ 0 → ∃ C : LocalSiegelChart U v1, C.f = f ∧ C.μ = 1 ∧ C.W = {v ∈ U.Ω | δ v ≠ 0} ∧
        (∀ i j, (fun v => C.extended_automorphy_subgroup v i j) ∈ 𝓜) ∧ ∀ γ ∈ U.Γ, (∀ v ∈ C.W, ∀ k, C.B k (act_on_analytic_coordinates γ v) = C.B k v) ∧
          ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, C.extended_automorphy_subgroup (act_on_analytic_coordinates γ v) = ε • (integral_matrix_over_ring ℂ γ * C.extended_automorphy_subgroup v)
def analytic_differential_condition_92 : Prop := analytic_coordinate_action_laws → analytic_independence_condition_11 → is_compatible_lie_extension → invariant_form_derivative_condition
def differential_family_condition_1 : Prop := ∀ (G : ℕ) (m κ : Type) [Fintype m] [Fintype κ] (U : siegel_uniformization_1 G m) (δ : invariant_forms_submodule G → ℂ) (ψ : invariant_forms_submodule G → κ → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → AnalyticOnNhd ℂ ψ {v ∈ U.Ω | δ v ≠ 0} →
    (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, δ v ≠ 0 → δ (act_on_analytic_coordinates γ v) = δ v ∧ ψ (act_on_analytic_coordinates γ v) = ψ v) →
    ∃ U' : siegel_uniformization_1 G (m ⊕ Option κ), U'.Γ = U.Γ ∧ U'.Ω = {v ∈ U.Ω | δ v ≠ 0} ∧
      U'.x = fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
def analytic_derivative_criterion : Prop := ∀ (κ : Type) [Fintype κ] (f : (κ → ℂ) → ℂ) (D : Set (κ → ℂ)), IsOpen D → DifferentiableOn ℂ f D →
  AnalyticOnNhd ℂ f D
def analytic_growth_condition_19 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) v1 (C : LocalSiegelChart U v1) (δ : invariant_forms_submodule G → ℂ),
  AnalyticOnNhd ℂ δ U.Ω → C.W = {v ∈ U.Ω | δ v ≠ 0} → has_polynomial_relation_on C.W (fun v p => U.x v (C.f p)) δ →
    (∀ γ ∈ U.Γ, ∀ v ∈ C.W, δ (act_on_analytic_coordinates γ v) = δ v ∧ ∀ k, C.B k (act_on_analytic_coordinates γ v) = C.B k v) →
    ∃ (n : ℕ) (U' : siegel_uniformization_1 G (Fin n)) (C' : LocalSiegelChart U' v1) (ι : m → Fin n), U'.Γ = U.Γ ∧ U'.Ω = C.W ∧ C'.W = C.W ∧
      C'.μ = C.μ ∧ C'.extended_automorphy_subgroup = C.extended_automorphy_subgroup ∧ C'.f = ι ∘ C.f ∧ (∀ v j, U'.x v (ι j) = U.x v j) ∧
      ∀ k i j, ∃ l, ∀ v, C'.B k v i j = U'.x v l
def analytic_family_condition_2 : Prop := is_compatible_lie_extension → differential_family_condition_1 → analytic_growth_condition_19
def analytic_derivative_condition_77 : Prop := ∀ (G : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 G m) (f : right_index_finset G → m), IsPreconnected U.Ω →
  (∃ v1 ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) →
    (∀ j, has_polynomial_relation_on U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) → ∃ P, uniformization_ideal_condition U P
def analytic_uniform_bound : Prop := zilber_pink_height_bound_1 → analytic_local_inverse_criterion → joint_observable_filtration → analytic_derivative_condition_77
def analytic_derivative_condition_12 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (c₀ : is_admissible_complex_matrix g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (HomogeneousConePresentation g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ commutator_eq_pairing_smul g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω
def analytic_derivative_constraint : Prop := analytic_number_field_condition_1 → is_admissible_matrix.vector_submodule_of_matrix → admissible_weight → analytic_independence_condition_2 → coordinate_lift_compatibility → siegel_domain_cover_and_ideal_condition → analytic_family_condition_8 → lifted_coordinate_det_and_transformation → analytic_differentiability_hypothesis_1 → invariant_form_derivative_condition → analytic_growth_condition_19 → analytic_derivative_condition_77 → analytic_derivative_condition_12

end is_admissible_matrix.holds_for_admissible_forms
