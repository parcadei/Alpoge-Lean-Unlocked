import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def analytic_continuation_condition_13 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (conjugate_point_condition g d e)) (Γ : Subgroup (GermExpressionBound g)), InvariantPrincipalOpenData h S Γ → IsPreconnected S → ∀ F F' : conjugate_point_condition g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def analytic_continuation_of_differential_subfield : Prop := differential_subfield_condition → analytic_continuation_condition_13
def constraint_indicator_product : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : BlockNormalFormConditions d m),
  analytic_coordinates_on Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, residue_weighted_subobject (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def joint_observable_filtration : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  analytic_coordinates_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, has_polynomial_relation_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def binary_cubic_value_1 : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : siegel_uniformization_1 g m) (Q : BlockNormalFormConditions d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, residue_weighted_subobject (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (wei_121 : d → ℂ) (σ : (d → ℂ) → EquivariantFiltrationFamily g Empty), AnalyticAt ℂ σ wei_121 ∧
      ∀ᶠ w in 𝓝 wei_121, Com_101 U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def analytic_parameter_condition : Prop := analytic_differential_hypothesis → local_section_analytic_continuity_condition → binary_cubic_value_1
def dedekind_weierstrass_of_integrality : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (conjugate_point_condition g (Fin n) Empty)) (Γ : Subgroup (GermExpressionBound g)), P.IsPrime →
    analytic_coordinates_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, has_polynomial_relation_on (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → InvariantPrincipalOpenData h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def analytic_family_continuity_condition : Prop := zilber_pink_height_bound_1 → joint_observable_filtration → dedekind_weierstrass_of_integrality
def analytic_polynomial_condition_29 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : siegel_uniformization_1 g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (conjugate_point_condition g (Fin n) Empty)) (Γ : Subgroup (GermExpressionBound g)), Γ ≤ U.Γ ∧ InvariantPrincipalOpenData h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def analyticity_condition : Prop := analytic_comparison_property → symplectic_action_continuity_condition → exists_dvd_of_box_dimension → automorphic_period_and_dual_lattice_laws → differential_subfield_condition → constraint_indicator_product → binary_cubic_value_1 → dedekind_weierstrass_of_integrality → analytic_polynomial_condition_29
def analytic_polynomial_hypothesis_1 : Prop := ∀ (g M : ℕ) (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ, ∃ F ∈ level_function_space M, ∀ v ∈ weight_submonoid g,
    (F (sym v) ≠ 0 ↔ v ∈ characteristic_locus M c₀ T ∧ MvPolynomial.eval (invariant_form_coefficient M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ level_function_space M, ∃ f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ, ∀ v ∈ characteristic_locus M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (invariant_form_coefficient M c₀ T v) f = 0)
def analytic_mv_polynomial_condition_2 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (WittCoordinateLift g), matrix_domain_condition (level_function_space M) W →
  (∃ v ∈ characteristic_locus M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ invariant_form_coefficient M c₀ T '' characteristic_locus M c₀ T ∧
    ∀ v ∈ characteristic_locus M c₀ T, (invariant_form_coefficient M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def analytic_polynomial_transfer_of_separation : Prop := mutual_dependence_and_separation_1 → analytic_polynomial_hypothesis_1 → analytic_mv_polynomial_condition_2
def adjoint_span_continuity_hypothesis : Prop := smoothness_condition → mutual_dependence_and_separation_1 → analytic_coordinate_action_laws → analytic_independence_condition_2 → lie_word_functionals → analytic_polynomial_hypothesis_1 → analytic_mv_polynomial_condition_2 → analytic_polynomial_condition_29 → analytic_continuation_condition_13 → lattice_pair_integral_polynomial_condition → siegel_analytic_condition → SiegelGeometry.local_approximation_bound

theorem analytic_criterion_of_field_tower (field_tower_polynomial_criterion : smoothness_condition) (fill : zilber_pink_height_bound_1) (deriv_eq_sub_base_value : mutual_dependence_and_separation_1) (analytic_criterion : analytic_coordinate_action_laws) (analytic_independence_3 : analytic_independence_condition_2) (dot_product_singleton_words : lie_word_functionals) (mon : lattice_pair_integral_polynomial_condition) (eq_zero_of_mem_kernel : siegel_analytic_condition)
    (finite_index_condition_51 : analytic_comparison_property) (polynomial_compatibility_14 : symplectic_action_continuity_condition) (c1 : exists_dvd_of_box_dimension) (analytic_condition_2 : local_section_analytic_continuity_condition) (polynomial_condition_7 : analytic_differential_hypothesis) (analytic_map_continuity_4 : automorphic_period_and_dual_lattice_laws) (analytic_continuity_13 : differential_subfield_condition) (matrix_parameter_continuity : analytic_continuation_of_differential_subfield) (f1 : constraint_indicator_product)
    (f2 : joint_observable_filtration) (map_ring_bifiltration_exp_mul_exp : analytic_parameter_condition) (lie_bracket_matrix_intertwine : analytic_family_continuity_condition) (h_arg_14207 : analyticity_condition) (bracket_eq_zero_of_fixed : analytic_polynomial_hypothesis_1) (bracket_map_of_fixed_vector : analytic_polynomial_transfer_of_separation) (sum_range_mul_projector : adjoint_span_continuity_hypothesis) : SiegelGeometry.local_approximation_bound :=
  sum_range_mul_projector field_tower_polynomial_criterion deriv_eq_sub_base_value analytic_criterion analytic_independence_3 dot_product_singleton_words bracket_eq_zero_of_fixed (bracket_map_of_fixed_vector deriv_eq_sub_base_value bracket_eq_zero_of_fixed) (h_arg_14207 finite_index_condition_51 polynomial_compatibility_14 c1 analytic_map_continuity_4 analytic_continuity_13 f1 (map_ring_bifiltration_exp_mul_exp polynomial_condition_7 analytic_condition_2) (lie_bracket_matrix_intertwine fill f2)) (matrix_parameter_continuity analytic_continuity_13) mon eq_zero_of_mem_kernel
end SiegelGeometry.holds_for_admissible_forms
