import P.IntegralityAndDegreeGrowthBounds_M83139

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Count_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def differentiable_germ_condition : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def exists_derivation_adjustment_for_square_bounds : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def ae_weighted_affine_slice_lintegral_lt_top : Prop := ∀ (n : ℕ) (G : Space_1 (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : Space_1 (n + 1),
  ∫⁻ z : Space_1 n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + exists_bounded_radical_certificate z) < ⊤

def ae_weighted_slice_integral_lt_top : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (g : X → ℝ≥0∞), U.radial_contraction_condition →
  ContinuousOn g U.Ω → U.paired_integrals_eq_diagonal g < ⊤ → ∀ᵐ a : Space_1 (n + 1),
    (U.slice a).paired_integrals_eq_diagonal (fun x => g x * ENNReal.ofReal (1 + exists_bounded_radical_certificate ((U.slice a).p x))) < ⊤

def homogeneous_separator_condition : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ), U.radial_contraction_condition →
  U.IsMeromorphicUnitAtCusp φ → ∃ χ, U.IsMeromorphicUnitAtCusp χ ∧ ∀ a g, U.DifferentiablePointGerm g → (∀ x ∉ U.Ω, g x = 0) → U.gram_form_eq_quadratic_of_sum a * g ∈ U.exists_spanning_families_of_power_bound φ → g ∈ U.derivation_coordinate_valuation χ

def boundary_regularity_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.radial_contraction_condition → U.SeparatedBasisData B → 1 ≤ m → ∀ᵐ a : Space_1 (n + 1), dim (U.exists_spanning_families_of_power_bound (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.exists_spanning_families_of_power_bound (B + (m : ℝ) • U.α)) + dim ((U.slice a).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.slice a).α))

def uniform_bounded_height_cardinality_bound : Prop := ∀ (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X 0) (φ : X → ℝ), U.radial_contraction_condition →
  dim (U.exists_spanning_families_of_power_bound φ) = U.finrank_adjoin_le_card_of_galois_labels

def complex_function_order_condition (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def boundary_function_space {X ι : Type} [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.DifferentiablePointGerm f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, complex_function_order_condition (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def complex_order (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def boundary_integrability_and_space_formula : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, complex_pullback_growth_condition (σ i) φ (a i)) →
    (C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + complex_order (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, complex_pullback_growth_condition (σ i) φ (a i)) →
    C.exists_spanning_families_of_power_bound (φ + (m : ℝ) • C.α) = boundary_function_space C β e σ (fun i => a i - complex_order (β i) (e i)) m

def integral_local_model_condition : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def continuous_derivative_condition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, complex_function_order_condition (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, complex_function_order_condition (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def continuous_differential_condition_26 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r →
  ∃ (b : Fin C.finrank_adjoin_le_card_of_galois_labels → X → ℂ) (w : Fin C.finrank_adjoin_le_card_of_galois_labels → ℤ), (∀ a, b a ∈ boundary_function_space C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (boundary_function_space C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.finrank_adjoin_le_card_of_galois_labels → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.exists_nearby_value_with_bounded_finset ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → complex_function_order_condition (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → complex_function_order_condition (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def analytic_period_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (boundary_function_space C β e σ ν m) : ℤ) = 2 * (m + 1) * C.finrank_adjoin_le_card_of_galois_labels - ∑ i, (2 * ν i + e i - 1)

def boundary_dimension_formula : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.radial_contraction_condition → C.boundary_chart_condition β e σ r → C.SeparatedBasisData B → 1 ≤ m →
    2 * (dim (C.exists_spanning_families_of_power_bound (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.finrank_adjoin_le_card_of_galois_labels + 2 * C.residue_degree_eq_finrank_of_surjective B + ∑ i, (complex_order (β i) (e i) : ℝ)

def resultant_specialization_bound : Prop := differentiable_germ_condition → exists_derivation_adjustment_for_square_bounds

def measure_continuity_of_contraction_and_valuation : Prop := EquivariantRadialContraction → exists_derivation_adjustment_for_square_bounds → midpoint_dimension_inequality

def period_transformation_condition_1 : Prop := EquivariantRadialContraction → slice_division_and_infinite_order_vanishing

def theta_differentiability_condition : Prop := EquivariantRadialContraction → ae_weighted_affine_slice_lintegral_lt_top → ae_weighted_slice_integral_lt_top

def analytic_pairing_condition : Prop := EquivariantRadialContraction → homogeneous_separator_condition

def continuous_differential_condition_15 : Prop := EquivariantRadialContraction → GermEmbedding → exists_derivation_adjustment_for_square_bounds → slice_division_and_infinite_order_vanishing → ae_weighted_slice_integral_lt_top → homogeneous_separator_condition → boundary_regularity_property

def has_continuous_derivative : Prop := EquivariantRadialContraction → uniform_bounded_height_cardinality_bound

def continuous_differentiability_condition_2 : Prop := EquivariantRadialContraction → boundary_regularity_property → local_prime_condition_3

def differential_continuity_condition_44 : Prop := EquivariantRadialContraction → ae_weighted_slice_integral_lt_top → measure_continuity_condition_3

def differentiability_condition_18 : Prop := EquivariantRadialContraction → weighted_sq_integral_interpolation → is_measure_continuous

def periodic_function_condition : Prop := EquivariantRadialContraction → boundary_integrability_and_space_formula

def analytic_expansion_condition : Prop := EquivariantRadialContraction → is_measure_continuous → integral_local_model_condition → continuous_differential_condition_26

def theta_transformation_condition : Prop := EquivariantRadialContraction → continuous_derivative_condition → continuous_differential_condition_26 → analytic_period_condition

def complex_differentiability_condition_2 : Prop := EquivariantRadialContraction → boundary_regularity_property → uniform_bounded_height_cardinality_bound → boundary_integrability_and_space_formula → analytic_period_condition → boundary_dimension_formula

def analytic_continuation_condition_17 : Prop := EquivariantRadialContraction → boundary_dimension_formula → simple_extension_condition

def differentiability_hypothesis_1 : Prop := EquivariantRadialContraction → boundary_integrability_and_space_formula → boundary_dimension_formula → exponential_integrability_inequality

structure ModelLiftingPrinciples : Prop where
  finite_endomorphism_identity : differentiable_germ_condition
  ae_integral_bound : ae_weighted_affine_slice_lintegral_lt_top
  exists_basis_with_norm_and_coeff_bounds : integral_local_model_condition
  differential_matrix_condition_2 : continuous_derivative_condition
  saturation : resultant_specialization_bound
  continuous_differential_condition_13 : measure_continuity_of_contraction_and_valuation
  arithmetic_polynomial_condition_18 : period_transformation_condition_1
  auxiliary_weight : theta_differentiability_condition
  intermediate_field_of_pair : analytic_pairing_condition
  differential_continuity_compatibility : continuous_differential_condition_15
  pointCount : has_continuous_derivative
  differentiability_condition_20 : continuous_differentiability_condition_2
  differentiability_condition_19 : differential_continuity_condition_44
  separation : differentiability_condition_18
  count_continuity : periodic_function_condition
  polynomial_count_condition : analytic_expansion_condition
  continuous_derivative_condition_19 : theta_transformation_condition
  finite_count_property : complex_differentiability_condition_2
  chart_compatibility : analytic_continuation_condition_17
  adjunction : differentiability_hypothesis_1

theorem ModelLiftingPrinciples.top (s : ModelLiftingPrinciples) (l : EquivariantRadialContraction) (x : GermEmbedding) (p : weighted_sq_integral_interpolation) :
    IntegralityAndDegreeGrowthBounds := by
  have saturation := s.saturation s.finite_endomorphism_identity
  have continuous_differential_condition_13 := s.continuous_differential_condition_13 l saturation
  have arithmetic_polynomial_condition_18 := s.arithmetic_polynomial_condition_18 l
  have auxiliary_weight := s.auxiliary_weight l s.ae_integral_bound
  have intermediate_field_of_pair := s.intermediate_field_of_pair l
  have differential_continuity_compatibility := s.differential_continuity_compatibility l x saturation arithmetic_polynomial_condition_18 auxiliary_weight intermediate_field_of_pair
  have pointCount := s.pointCount l
  have differentiability_condition_20 := s.differentiability_condition_20 l differential_continuity_compatibility
  have differentiability_condition_19 := s.differentiability_condition_19 l auxiliary_weight
  have separation := s.separation l p
  have count_continuity := s.count_continuity l
  have polynomial_count_condition := s.polynomial_count_condition l separation s.exists_basis_with_norm_and_coeff_bounds
  have continuous_derivative_condition_19 := s.continuous_derivative_condition_19 l s.differential_matrix_condition_2 polynomial_count_condition
  have finite_count_property := s.finite_count_property l differential_continuity_compatibility pointCount count_continuity continuous_derivative_condition_19
  have chart_compatibility := s.chart_compatibility l finite_count_property
  have adjunction := s.adjunction l count_continuity finite_count_property
  exact ⟨continuous_differential_condition_13, arithmetic_polynomial_condition_18, differentiability_condition_20, differentiability_condition_19, chart_compatibility, adjunction, separation⟩

end w_arith.PolynomialLinearAlgebra_1.Count_1
