import P.ValuedSubspaceLaws_M58685

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def GermEmbedding : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1))
  (a : Space_1 (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.radial_contraction_condition → (U.slice a).Δ ≠ 0 →
  (∀ i, U.DifferentiablePointGerm (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).exists_polynomial_of_independent_ratios ((U.slice a).vanishing_of_torsion_vanishing g c m),
    ∃ F ∈ U.exists_polynomial_of_independent_ratios (U.vanishing_of_torsion_vanishing g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + exists_bounded_radical_certificate a) * (U.slice a).paired_integrals_eq_diagonal fun x => ‖f x‖ₑ ^ 2 * (U.slice a).vanishing_of_torsion_vanishing g c m x

def weighted_sq_integral_interpolation : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.radial_contraction_condition → (∀ i, U.DifferentiablePointGerm (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < sq_le_sum_norm_pow_sq g x₀ →
    ∃ F ∈ U.exists_polynomial_of_independent_ratios (U.vanishing_of_torsion_vanishing g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * U.vanishing_of_torsion_vanishing g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + exists_bounded_radical_certificate (U.p x₀)) ^ n * sq_le_sum_norm_pow_sq g x₀ ^ (-c))

def LaurentChainConditions {d : ℕ} (E : ℕ → GradedTopologicalSpace (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2)) (L : X → ℝ) (c : ℝ), U.radial_contraction_and_connected → U.boundary_flag_compatible y → U.regular_real_function L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).derivation_coordinate_valuation (L ∘ (E j).proj y))) →
    ∃ᶠ l in exists_finite_coordinates_of_rel_prime n, (U.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective (exists_bounded_degree_map y) ≤ 2 * (U.exists_branched_fibers_and_pullback l).residue_degree_eq_finrank_of_surjective L

def number_field_polynomial_log_estimate : Prop := ∀ d : ℕ, ∃ E : ℕ → GradedTopologicalSpace (d + 2), LaurentChainConditions E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def BoundaryClosedFlags.exists_simultaneous_valuation_witness (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • exists_bounded_degree_map y + (v.2.2 : ℝ) • κ

structure BoundaryClosedFlags.ExponentialIntegrabilityBounds (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.SeparatedBasisData (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * exists_aeval_compatible_specialization y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.Isc_100 π e → pullback_coordinate_condition y π →
    (U.pull π).exists_spanning_families_of_power_bound (U.exists_simultaneous_valuation_witness y κ v ∘ π) ⊆ (U.pull π).derivation_coordinate_valuation ((κ + U.exists_simultaneous_valuation_witness y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.derivation_coordinate_valuation ((k : ℝ) • U.exists_simultaneous_valuation_witness y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.DifferentiablePointGerm f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.exists_simultaneous_valuation_witness y κ v x + c * U.α x)) ∧
      sq_le_sum_norm_pow_sq σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def Positivity_1 : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (y : X → Space_1 (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.radial_contraction_and_connected → IsOpen U.Ω → U.boundary_flag_compatible y →
    U.Indep (fun i x => y x (b i)) 1 → U.ExponentialIntegrabilityBounds y κ → ∀ ε > (0 : ℝ), U.EffectiveForm_1 (κ - exists_bounded_degree_map y + ε • U.α)

structure WittHomogeneityHypotheses : Prop where
  mem_weight_subgroup_of_block_diagonal : Hyperbolic_1.matrix_analyticity_hypothesis
  green : Hyperbolic_1.analytic_differential_hypothesis_1
  analytic_ball_subalgebra : Hyperbolic_1.analytic_map_measure_condition
  structural_condition_22 : Hyperbolic_1.analytic_derivative_condition_16
  scaled_weight_operator : Hyperbolic_1.analytic_function_regularity
  basic : Hyperbolic_1.analytic_derivative_condition_19
  weak : Hyperbolic_1.analytic_map_differential_condition
  exists_uniform_distance_coefficient : Hyperbolic_1.differential_data_analytic_condition

structure EquivariantRadialContraction : Prop where
  bound_index : WittHomogeneityHypotheses
  analytic_family_specialization_1 : extend_family_off_zero_locus
  mass : meromorphic_differential_condition_1
  cover : padic_subfield_polynomial_continuity
  slice : valued_field_extension_condition_3
  line : meromorphic_derivative_condition
  differentiability_condition_13 : meromorphic_extension_condition_2
  germ_control_of_bounded_norm : meromorphic_differential_condition
  bernstein : fiber_sum_growth_of_closed_ball_bound
  pointwise : analytic_measure_condition
  module_condition : meromorphic_derivative_condition_3
  change : mv_polynomial_absolute_value_condition_2
  finite_index_condition_30 : ratio_coordinates_on_nonvanishing_domain
  homogeneous_ideal_dependence : finite_support_field_condition
  level_seven_fiber_relations : meromorphic_extension_condition_8
  meromorphic_differential_condition_2 : meromorphic_derivative_condition_1
  degree : ValuedSubspaceLaws
  exists_nonsingular_derivative_matrix : kernel_local_power_decay

end w_arith.PolynomialLinearAlgebra_1
