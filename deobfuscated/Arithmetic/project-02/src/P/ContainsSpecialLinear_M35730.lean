import P.Value_M02877
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

open Set Filter Topology Metric

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
open Genus_1 (small projective_image_absolute_value_bound_condition)
open ConePolynomialSystem (row_100 localized_indicator_weight_sub_eq compatible_pair_matrix)

def valuation_subring_derivation_family_condition {X ι : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.boundary_chart_condition β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ complex_pullback_growth_condition (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def matrix_image_polynomial_specialization_condition : Prop := ∀ (g n : ℕ) (M M' : ℂ → CyclicInvariantDivisor ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).eval2_pderiv_sum_smul_map p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).card_mul_error_le = (M' 0).card_mul_error_le ∧ (M' s).theta_value_entry_nonvanishing) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).IsForm_1 (M 0).card_mul_error_le ∧ ∃ Φ, (M s).OrderedFamilyIso (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * row_100 (M' s).toFixedPairDecomposition (M 0).toFixedPairDecomposition) ^ j * (M s).val i j‖ ≤ B

def analytic_derivative_condition_1 : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → CyclicInvariantDivisor ℂ g n), 0 < g → IntegralProjectiveFamily M N e M' →
  (∀ s, (M s).IsForm_1 (M 0).card_mul_error_le ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : sta_100 n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).eval2_pderiv_sum_smul_map p‖ * ‖s‖ ^ (p.weighted_norm_mul_le.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, compatible_pair_matrix (M s).toFixedPairDecomposition H →
      c * ‖s‖ ^ (2 * ((∑ a, localized_indicator_weight_sub_eq (M 0).toFixedPairDecomposition a : ℕ) * (e / N) - v)) ≤ H.det.re

def analytic_coefficient_growth : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X 1)
  (M : X → CyclicInvariantDivisor ℂ g n) (ψ : X → ℝ), 0 < g → U.radial_contraction_condition → (∀ p, U.is_differentiable_function fun x => (M x).eval2_pderiv_sum_smul_map p) →
  (∀ x, (M x).IsForm_1 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.matrix_orbit_condition σ → ∃ N e M', IntegralProjectiveFamily (M ∘ σ) N e M' ∧ complex_pullback_growth_condition σ ψ (-e / N)) →
    valuation_subring_derivation_family_condition U ψ (fun p x => (M x).eval2_pderiv_sum_smul_map p) (fun p => p.weighted_norm_mul_le.toNat) (∑ i ∈ S₀, i)

def ContainsSpecialLinear_1 : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.radial_contraction_and_connected → U.IsMeromorphicUnitAtCusp ψ → (∀ p, U.is_differentiable_function (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : BoundaryClosedFlags X 1, C.radial_contraction_condition → (∀ f, U.is_differentiable_function f → C.is_differentiable_function f) →
    (∀ σ, C.matrix_orbit_condition σ → U.matrix_orbit_condition σ) → valuation_subring_derivation_family_condition C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.EffectiveForm_1 ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def number_field_ideal_hypothesis_2 : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.radial_contraction_and_connected → (∀ p, U.is_differentiable_function (c p)) → valuation_subring_derivation_family_condition U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure ArithmeticProductHypotheses : Prop where
  blocks : ConePolynomialSystem.ArithmeticProductHypotheses
  structural_condition_14 : ConePolynomialSystem.DifferentialExactnessHypotheses
  regularity_condition_1 : ConePolynomialSystem.PrimeFamilyEstimates
  analytic_differential_condition_90 : ConePolynomialSystem.eventual_det_re_lower_bound
  number_field_polynomial_condition_220 : ConePolynomialSystem.leading_coordinate_height_bound
  analytic_derivative_condition_15 : ConePolynomialSystem.analytic_function_property
  positive : ConePolynomialSystem.point_family_bound
  coordinate_frame_of_jacobian_ne_zero : ConePolynomialSystem.differentiable_germ_flag_compatibility
  finset_integral_spec : projective_image_absolute_value_bound_condition
  points : ResidueMetricCompatibility

def integral_derivation_condition_1 : Prop := ArithmeticProductHypotheses → matrix_image_polynomial_specialization_condition

def analytic_map_regularity_condition : Prop := ArithmeticProductHypotheses → matrix_image_polynomial_specialization_condition → analytic_derivative_condition_1

def analytic_coeff_growth_of_prime_estimates : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → analytic_derivative_condition_1 → analytic_coefficient_growth

def differential_integral_compatibility_1 : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → ContainsSpecialLinear_1

def ideal_hypothesis_of_radial_contraction : Prop := EquivariantRadialContraction → number_field_ideal_hypothesis_2

def differential_integrality_condition : Prop := EquivariantRadialContraction → ArithmeticProductHypotheses → analytic_coefficient_growth → ContainsSpecialLinear_1 → number_field_ideal_hypothesis_2 → effective_form_and_divisor_rigidity

structure ModelLiftingPrinciples : Prop where
  iterated_degree_bound : integral_derivation_condition_1
  polynomial_level_bound_1 : analytic_map_regularity_condition
  exists_large_parameter_threshold : analytic_coeff_growth_of_prime_estimates
  exi_138 : differential_integral_compatibility_1
  constant : ideal_hypothesis_of_radial_contraction
  integral_finset_of_finite_data : differential_integrality_condition

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (e : ArithmeticProductHypotheses) :
    effective_form_and_divisor_rigidity := by
  have iterated_degree_bound := s.iterated_degree_bound e
  have polynomial_level_bound_1 := s.polynomial_level_bound_1 e iterated_degree_bound
  have exists_large_parameter_threshold := s.exists_large_parameter_threshold l e polynomial_level_bound_1
  have exi_138 := s.exi_138 l e
  have constant := s.constant l
  have integral_finset_of_finite_data := s.integral_finset_of_finite_data l e exists_large_parameter_threshold exi_138 constant
  exact integral_finset_of_finite_data

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.Pol_100
