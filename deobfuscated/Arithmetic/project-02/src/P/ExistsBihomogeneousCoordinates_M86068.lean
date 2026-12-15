import P.EquivariantRadialContraction_M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def analytic_derivative_bound : Prop := ∀ (n : ℕ) (O : Set (Space_1 n)) (h : Space_1 n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : Space_1 n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + exists_bounded_radical_certificate ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def BoundedSpecialization : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + exists_bounded_radical_certificate ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + exists_bounded_radical_certificate ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def analytic_condition_on_differentials : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.is_differentiable_function fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.is_differentiable_function f → U.is_differentiable_function g → U.is_differentiable_function (f + g) ∧ U.is_differentiable_function (f * g)) ∧
  (∀ f g, U.is_differentiable_function f → EqOn f g U.Ω → U.is_differentiable_function g) ∧
  ∀ f, U.is_differentiable_function f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.exists_nearby_value_with_bounded_finset ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def chart_polynomial_power_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.radial_contraction_condition → (∀ i, U.is_differentiable_function (W i)) → (∀ x ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + exists_bounded_radical_certificate (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * sq_le_sum_norm_pow_sq W x

def exterior_growth_of_unit_circle_bound : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = sq_le_sum_norm_pow_sq f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def small_chart_oscillation_le_one : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (B : X → ℝ), U.radial_contraction_condition →
  U.SeparatedBasisData B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.evaluation_chart_condition (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + exists_bounded_radical_certificate ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def Algebraic_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (h : X → ℂ), U.radial_contraction_and_connected →
  U.is_differentiable_function h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.is_differentiable_function (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.is_differentiable_function (f i)) → U.Indep f h → U.is_differentiable_function g → U.is_differentiable_function g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def analytic_differentiation_condition_2 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (f : X → ℂ), U.radial_contraction_condition →
  U.is_differentiable_function f → ∃ D : Fin n → X → ℂ, (∀ j, U.is_differentiable_function (D j)) ∧ ∀ O σ, U.evaluation_chart_condition O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def mat_100 {X : Type} {n : ℕ} (U V : BoundaryClosedFlags X n) : BoundaryClosedFlags X n := ⟨V.Ω, U.p, U.Δ⟩

def analytic_extension_condition_1 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X n) (J : X → ℂ), U.radial_contraction_and_connected →
  U.has_unit_multiplier V J → V.radial_contraction_and_connected ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.Isc_100 π d → V.Isc_100 π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((mat_100 U V).pull π).DifferentiablePointGerm f ↔ (V.pull π).DifferentiablePointGerm f) ∧
      ∀ f, (U.pull π).is_differentiable_function f → (V.pull π).is_differentiable_function f

def chart_integral_change_of_variables : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BoundaryClosedFlags X n) (J : X → ℂ), U.radial_contraction_and_connected →
  U.has_unit_multiplier V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.paired_integrals_eq_diagonal g = U.paired_integrals_eq_diagonal fun x => ‖J x‖ₑ ^ 2 * g x

def punctured_ball_power_parametrization : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (meromorphic_domain (e i) r) ∧
      ∀ s ∈ meromorphic_domain (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ meromorphic_domain (e z.1) r ∧ σ z.1 z.2 = x

def analytic_coordinate_condition_10 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.paired_integrals_eq_diagonal (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in meromorphic_domain (e i) (r / 2), g (σ i s) * ‖deriv (meromorphic_factor (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def local_derivative_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, complex_pullback_growth_condition (σ i) φ (a i)) → C.boundary_control φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.finrank_adjoin_le_card_of_galois_labels

def analytic_chart_condition_9 : Prop := WittHomogeneityHypotheses → meromorphic_extension_condition_2 → analytic_derivative_bound

def analytic_boundary_condition : Prop := WittHomogeneityHypotheses → meromorphic_extension_condition_2

def analytic_germ_condition_1 : Prop := analytic_derivative_bound → extend_family_off_zero_locus

def analytic_chart_condition_10 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition_1

def polynomial_continuity_of_product_eval_congr : Prop := extend_family_off_zero_locus → padic_subfield_polynomial_continuity

def disjoint_index_blocks_hypothesis : Prop := WittHomogeneityHypotheses → analytic_derivative_bound → meromorphic_extension_condition_2 → Liouville

def analytic_derivative_condition_91 : Prop := extend_family_off_zero_locus → Liouville → analytic_condition_on_differentials

def analytic_differential_condition_5 : Prop := extend_family_off_zero_locus → Liouville → analytic_condition_on_differentials → chart_polynomial_power_bound

def analytic_inverse_condition_2 : Prop := extend_family_off_zero_locus → analytic_condition_on_differentials → chart_polynomial_power_bound → meromorphic_differential_condition

def differentiability_transfer_condition : Prop := analytic_derivative_bound → extend_family_off_zero_locus → valued_field_extension_condition_3

def analytic_regularity_condition_2 : Prop := valued_field_extension_condition_3 → meromorphic_derivative_condition

def analytic_differential_condition_50 : Prop := extend_family_off_zero_locus → exterior_growth_of_unit_circle_bound → fiber_sum_growth_of_closed_ball_bound

def analytic_differentiability_condition_16 : Prop := WittHomogeneityHypotheses → extend_family_off_zero_locus → BoundedSpecialization → chart_polynomial_power_bound → small_chart_oscillation_le_one

def auxiliary_existence_condition : Prop := WittHomogeneityHypotheses → extend_family_off_zero_locus → BoundedSpecialization → small_chart_oscillation_le_one → analytic_measure_condition

def differentiability_condition_for_analytic_maps : Prop := WittHomogeneityHypotheses → extend_family_off_zero_locus → kernel_local_power_decay

def analytic_growth_condition_12 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition_1 → meromorphic_differential_condition → fiber_sum_growth_of_closed_ball_bound → analytic_measure_condition → kernel_local_power_decay → meromorphic_derivative_condition_3

def valuation_norm_compatibility : Prop := extend_family_off_zero_locus → analytic_condition_on_differentials → Algebraic_1

def analytic_root_condition : Prop := WittHomogeneityHypotheses → extend_family_off_zero_locus → BoundedSpecialization → analytic_differentiation_condition_2

def analytic_differentiability_condition_13 : Prop := WittHomogeneityHypotheses → analytic_derivative_bound → extend_family_off_zero_locus → padic_subfield_polynomial_continuity → meromorphic_differential_condition → analytic_extension_condition_1

def analytic_extension_condition_58 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition_1 → analytic_extension_condition_1 → chart_integral_change_of_variables

def auxiliary_condition_1 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition_1 → padic_subfield_polynomial_continuity → meromorphic_extension_condition_2 → analytic_extension_condition_1 → chart_integral_change_of_variables → mv_polynomial_absolute_value_condition_2

def analytic_chart_condition_2 : Prop := WittHomogeneityHypotheses → extend_family_off_zero_locus → meromorphic_differential_condition → Algebraic_1 → analytic_differentiation_condition_2 → ratio_coordinates_on_nonvanishing_domain

def analytic_differentiability_condition_30 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition → Algebraic_1 → ratio_coordinates_on_nonvanishing_domain → finite_support_field_condition

def analytic_coordinate_condition_12 : Prop := punctured_ball_power_parametrization → meromorphic_extension_condition_8

def analytic_extension_condition_15 : Prop := extend_family_off_zero_locus → meromorphic_differential_condition_1 → analytic_coordinate_condition_10

def analytic_differential_condition_81 : Prop := extend_family_off_zero_locus → local_derivative_condition

def analytic_regular_condition_3 : Prop := extend_family_off_zero_locus → analytic_coordinate_condition_10 → local_derivative_condition → meromorphic_derivative_condition_1

def analytic_derivative_condition_105 : Prop := extend_family_off_zero_locus → padic_subfield_polynomial_continuity → meromorphic_differential_condition → meromorphic_extension_condition_8 → meromorphic_derivative_condition_1 → ValuedSubspaceLaws

structure ModelLiftingPrinciples : Prop where
  field_tower_derivation_property_of_uniformity : BoundedSpecialization
  analytic_continuity_8 : exterior_growth_of_unit_circle_bound
  continuous_measure_estimate_1 : punctured_ball_power_parametrization
  geometric_polynomial_criterion : analytic_chart_condition_9
  differentiability_condition_13 : analytic_boundary_condition
  polynomial_property_of_reduction : analytic_germ_condition_1
  intermediate_field_condition_86 : analytic_chart_condition_10
  dual_polynomial_continuity_condition : polynomial_continuity_of_product_eval_congr
  liouville : disjoint_index_blocks_hypothesis
  polynomial_specialization_1 : analytic_derivative_condition_91
  measure_comparison : analytic_differential_condition_5
  extended_measure_bound : analytic_inverse_condition_2
  polynomial_valuation_condition_7 : differentiability_transfer_condition
  meromorphic_height_condition : analytic_regularity_condition_2
  bernstein : analytic_differential_condition_50
  oscillation : analytic_differentiability_condition_16
  pointwise : auxiliary_existence_condition
  finite_index_condition_5 : differentiability_condition_for_analytic_maps
  module_condition : analytic_growth_condition_12
  is_algebraic_of_is_integral_adjoin : valuation_norm_compatibility
  constant_field_coordinate_derivation : analytic_root_condition
  continuity_estimate_3 : analytic_differentiability_condition_13
  measure_continuity : analytic_extension_condition_58
  submodule_eq_2 : auxiliary_condition_1
  finite_index_condition_30 : analytic_chart_condition_2
  homogeneous_ideal_dependence : analytic_differentiability_condition_30
  polynomial_expansion_2 : analytic_coordinate_condition_12
  finite_measure_bound_6 : analytic_extension_condition_15
  finite_support_bound : analytic_differential_condition_81
  meromorphic_differential_condition_2 : analytic_regular_condition_3
  polynomial_representation : analytic_derivative_condition_105

theorem ModelLiftingPrinciples.exists_bihomogeneous_coordinates (s : ModelLiftingPrinciples) (k : WittHomogeneityHypotheses) : EquivariantRadialContraction := by
  have rem := s.differentiability_condition_13 k
  have bounded_complexity_polynomial_locus := s.geometric_polynomial_criterion k rem
  have sh := s.polynomial_property_of_reduction bounded_complexity_polynomial_locus
  have map_tensor_action_1 := s.intermediate_field_condition_86 sh
  have co := s.dual_polynomial_continuity_condition sh
  have li := s.liouville k bounded_complexity_polynomial_locus rem
  have bifiltration_and_deriv_compatibility_of_over := s.polynomial_specialization_1 sh li
  have fl := s.measure_comparison sh li bifiltration_and_deriv_compatibility_of_over
  have local_congruence_of_intertwining := s.extended_measure_bound sh bifiltration_and_deriv_compatibility_of_over fl
  have sl := s.polynomial_valuation_condition_7 bounded_complexity_polynomial_locus sh
  have be := s.bernstein sh s.analytic_continuity_8
  have exists_uniform_valuation_bound_of_is_algebraic := s.pointwise k sh s.field_tower_derivation_property_of_uniformity (s.oscillation k sh s.field_tower_derivation_property_of_uniformity fl)
  have map_mul_epsilon_eq := s.finite_index_condition_5 k sh
  have al := s.is_algebraic_of_is_integral_adjoin sh bifiltration_and_deriv_compatibility_of_over
  have ch := s.continuity_estimate_3 k bounded_complexity_polynomial_locus sh co local_congruence_of_intertwining
  have re := s.finite_index_condition_30 k sh local_congruence_of_intertwining al (s.constant_field_coordinate_derivation k sh s.field_tower_derivation_property_of_uniformity)
  have en := s.polynomial_expansion_2 s.continuous_measure_estimate_1
  have el := s.meromorphic_differential_condition_2 sh (s.finite_measure_bound_6 sh map_tensor_action_1) (s.finite_support_bound sh)
  exact ⟨k, sh, map_tensor_action_1, co, sl, s.meromorphic_height_condition sl, rem, local_congruence_of_intertwining, be, exists_uniform_valuation_bound_of_is_algebraic, s.module_condition sh map_tensor_action_1 local_congruence_of_intertwining be exists_uniform_valuation_bound_of_is_algebraic map_mul_epsilon_eq,
    s.submodule_eq_2 sh map_tensor_action_1 co rem ch (s.measure_continuity sh map_tensor_action_1 ch), re, s.homogeneous_ideal_dependence sh local_congruence_of_intertwining al re, en, el,
    s.polynomial_representation sh co local_congruence_of_intertwining en el, map_mul_epsilon_eq⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
