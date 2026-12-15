import P.EquivariantRadialContraction_M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate analytic_map_measure_condition)

variable {X : Type} {n d : ℕ}

def map_pow_and_aeval_of_map_mul_right (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) : Set (Space_1 n) := {ζ | ∀ i, ‖ζ i - h_loc_4676 i‖ < ρ i}

def exists_mul_representative {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def field_tower_derivation_property_of_uniformity {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure PowerSeriesFrobeniusLift (X : Type) (n : ℕ) where
  V : BoundaryClosedFlags X n
  J : X → ℂ
  c : Space_1 n
  r : ℝ
  ι : Space_1 n → X

namespace PowerSeriesFrobeniusLift
variable (T : PowerSeriesFrobeniusLift X n)

def prime_quotient_substitution_relations : Set (Space_1 n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def isomorphic_blowup_sequences (φ : X → ℝ) (l : Space_1 n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.prime_quotient_substitution_relations, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def ideal_character_condition (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.prime_quotient_substitution_relations ∧ T.isomorphic_blowup_sequences φ l

def WeightedCoordinateMonomial (y : X → Space_1 d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : Space_1 n → Space_1 d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.prime_quotient_substitution_relations, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖field_tower_derivation_property_of_uniformity (Y ζ)‖ ∧ ‖field_tower_derivation_property_of_uniformity (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def FiniteLeftContinuousFiltration [TopologicalSpace X] (U : BoundaryClosedFlags X n) : Prop := U.has_unit_multiplier T.V T.J ∧ 0 < T.r ∧ T.V.evaluation_chart_condition T.prime_quotient_substitution_relations T.ι

end PowerSeriesFrobeniusLift

variable [TopologicalSpace X]

def field_coordinate_relations {N : ℕ} (U : BoundaryClosedFlags X n) (T : Fin N → PowerSeriesFrobeniusLift X n) : Prop := (∀ γ, (T γ).FiniteLeftContinuousFiltration U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure SmoothValuationAtlas {N : ℕ} (U : BoundaryClosedFlags X n) (y : X → Space_1 d) (κ : X → ℝ) (T : Fin N → PowerSeriesFrobeniusLift X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : field_coordinate_relations U T
  free : U.SeparatedBasisData (κ + (c : ℝ) • U.α)
  integral_of_derivation_valuation_bounds : ∀ γ, U.DifferentiablePointGerm (σ γ)
  associated_cartier_divisor : ∀ γ, (T γ).isomorphic_blowup_sequences U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).WeightedCoordinateMonomial y (a γ)
  canonical : ∀ γ, (T γ).isomorphic_blowup_sequences κ fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ
  evaluation_at_injective_places : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').prime_quotient_substitution_relations, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def polynomial_zero_null_and_complement_preconnected : Prop := ∀ (n : ℕ) (O : Set (Space_1 n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : Space_1 n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def differentiability_condition_41 : Prop := ∀ (n : ℕ) (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : Space_1 n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval h_loc_4676 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F h_loc_4676‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def quotient_differential_continuity_condition : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (V : Fin N → BoundaryClosedFlags X n)
  (J : Fin N → X → ℂ), U.radial_contraction_and_connected → (∀ γ, U.has_unit_multiplier (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.Isc_100 π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def smooth_family_condition : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : BoundaryClosedFlags X n)
  (y : X → Space_1 d) (π : X' → X) (O : Set (Space_1 n)) (ι : Space_1 n → X) (Y : Space_1 n → Space_1 d) (h_loc_4676 : Space_1 n) (z₀ : X'),
  V.Isc_100 π e → pullback_coordinate_condition y π → IsOpen O → Convex ℝ O → V.evaluation_chart_condition {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  h_loc_4676 ∈ O → MvPolynomial.eval h_loc_4676 V.Δ ≠ 0 → π z₀ = ι h_loc_4676 →
    ∃ τ, (V.pull π).evaluation_chart_condition {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ h_loc_4676 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def weighted_norm_sq_le_jacobian_bound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (T : PowerSeriesFrobeniusLift X n) (φ : X → ℝ),
  U.radial_contraction_and_connected → T.FiniteLeftContinuousFiltration U → ContinuousOn φ U.Ω → T.ideal_character_condition φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (h_loc_4676 : Space_1 n) (ρ : Fin n → ℝ) (τ : Space_1 n → X'), U.Isc_100 π e →
    (U.pull π).DifferentiablePointGerm f → (U.pull π).paired_integrals_eq_diagonal (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → h_loc_4676 ∈ T.prime_quotient_substitution_relations → map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).evaluation_chart_condition (map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations) τ →
    (∀ ζ ∈ map_pow_and_aeval_of_map_mul_right h_loc_4676 ρ ∩ T.prime_quotient_substitution_relations, π (τ ζ) = T.ι ζ) →
      ‖f (τ h_loc_4676)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι h_loc_4676)) * ‖T.J (T.ι h_loc_4676)‖ ^ 2

def uniform_flag_lifting_condition (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], BoundaryClosedFlags X n → (X → Space_1 (d + 2)) → (X → ℝ) →
    (Fin N → PowerSeriesFrobeniusLift X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : X → Space_1 (d + 2)) (κ : X → ℝ)
    (T : Fin N → PowerSeriesFrobeniusLift X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.radial_contraction_and_connected → U.boundary_flag_compatible y →
      SmoothValuationAtlas U y κ T σ a c → P U y κ T c

def cusp_unit_continuity_and_equivariance : Prop := uniform_flag_lifting_condition fun U y κ T _ => ∀ v,
  U.IsMeromorphicUnitAtCusp (U.exists_simultaneous_valuation_witness y κ v) ∧ ContinuousOn (U.exists_simultaneous_valuation_witness y κ v) U.Ω ∧ ∀ γ, (T γ).ideal_character_condition (U.exists_simultaneous_valuation_witness y κ v)

def paired_integral_lt_top_of_chart_bounds : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (T : Fin N → PowerSeriesFrobeniusLift X n) (G : X → ℝ),
  U.radial_contraction_and_connected → field_coordinate_relations U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).prime_quotient_substitution_relations, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (G x)) < ⊤

def continuous_differentiability_condition : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : Space_1 n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖exists_mul_representative a ζ‖ ^ 2) < ⊤

def abs_valuation_compatibility_1 : Prop := uniform_flag_lifting_condition fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * exists_aeval_compatible_specialization y x))) < ⊤

def boundary_flag_growth_condition : Prop := uniform_flag_lifting_condition fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.Isc_100 π e → pullback_coordinate_condition y π →
    (U.pull π).exists_spanning_families_of_power_bound (U.exists_simultaneous_valuation_witness y κ v ∘ π) ⊆ (U.pull π).derivation_coordinate_valuation ((κ + U.exists_simultaneous_valuation_witness y κ v) ∘ π)

def continuous_extension_condition_10 : Prop := uniform_flag_lifting_condition fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.derivation_coordinate_valuation ((k : ℝ) • U.exists_simultaneous_valuation_witness y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.DifferentiablePointGerm f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.exists_simultaneous_valuation_witness y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      sq_le_sum_norm_pow_sq s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def germ_witness_extends_to_closure : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.radial_contraction_condition → U.IsMeromorphicUnitAtCusp φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.DifferentiablePointGerm f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.DifferentiablePointGerm f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def exponential_integrability_flag_lifting : Prop := uniform_flag_lifting_condition fun U y κ _ _ => U.ExponentialIntegrabilityBounds y κ

def complex_differentiability_condition_1 : Prop := analytic_map_measure_condition → meromorphic_extension_condition_2 → polynomial_zero_null_and_complement_preconnected → differentiability_condition_41
def local_derivative_bound_2 : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition
def differentiable_chart_condition_1 : Prop := polynomial_zero_null_and_complement_preconnected → smooth_family_condition
def continuous_derivative_condition_22 : Prop := EquivariantRadialContraction → differentiability_condition_41 → weighted_norm_sq_le_jacobian_bound
def differentiability_condition_21 : Prop := EquivariantRadialContraction → cusp_unit_continuity_and_equivariance
def uniform_continuity_condition : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition → paired_integral_lt_top_of_chart_bounds
def derivative_extension_property : Prop := EquivariantRadialContraction → cusp_unit_continuity_and_equivariance → paired_integral_lt_top_of_chart_bounds → continuous_differentiability_condition → abs_valuation_compatibility_1
def boundary_flag_growth_of_matrix_lifting : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition → smooth_family_condition → weighted_norm_sq_le_jacobian_bound → cusp_unit_continuity_and_equivariance → boundary_flag_growth_condition
def differentiable_composition_condition_1 : Prop := EquivariantRadialContraction → weighted_sq_integral_interpolation → quotient_differential_continuity_condition → weighted_norm_sq_le_jacobian_bound → cusp_unit_continuity_and_equivariance → continuous_extension_condition_10
def local_continuity_condition : Prop := EquivariantRadialContraction → germ_witness_extends_to_closure
def differential_continuity_of_boundary_growth : Prop := EquivariantRadialContraction → quotient_differential_continuity_condition → cusp_unit_continuity_and_equivariance → abs_valuation_compatibility_1 → boundary_flag_growth_condition → continuous_extension_condition_10 → germ_witness_extends_to_closure → exponential_integrability_flag_lifting

theorem finite_evaluation_consequence (integral_of_derivation_valuation_bounds : analytic_map_measure_condition) (connected : polynomial_zero_null_and_complement_preconnected) (mean : complex_differentiability_condition_1) (common : local_derivative_bound_2)
    (lift : differentiable_chart_condition_1) (bound : continuous_derivative_condition_22) (comb : differentiability_condition_21) (cover : uniform_continuity_condition)
    (integral : continuous_differentiability_condition) (finite : derivative_extension_property) (evaluation_at_injective_places : boundary_flag_growth_of_matrix_lifting) (h_arg_13809 : differentiable_composition_condition_1) (limit : local_continuity_condition)
    (canonical : differential_continuity_of_boundary_growth) (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (point : weighted_sq_integral_interpolation) : exponential_integrability_flag_lifting :=
  have hc := common exists_bihomogeneous_coordinates
  have hb := bound exists_bihomogeneous_coordinates (mean integral_of_derivation_valuation_bounds exists_bihomogeneous_coordinates.differentiability_condition_13 connected)
  canonical exists_bihomogeneous_coordinates hc (comb exists_bihomogeneous_coordinates) (finite exists_bihomogeneous_coordinates (comb exists_bihomogeneous_coordinates) (cover exists_bihomogeneous_coordinates hc) integral)
    (evaluation_at_injective_places exists_bihomogeneous_coordinates hc (lift connected) hb (comb exists_bihomogeneous_coordinates)) (h_arg_13809 exists_bihomogeneous_coordinates point hc hb (comb exists_bihomogeneous_coordinates)) (limit exists_bihomogeneous_coordinates)

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
