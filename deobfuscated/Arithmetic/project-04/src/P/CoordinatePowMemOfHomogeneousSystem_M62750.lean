import P.HomogeneousSystemOfIntegralExtension_M32130
import P.AnalyticLocalSection_M37608

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace w_arith.Brody_1
open Hyperbolic_1

variable {n : ℕ}

def weighted_local_condition (c : ℝ) (w : Space_1 n → ℝ) (y : Space_1 n) : Prop :=
  ∀ ψ : Space_1 n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → local_function_bound c ψ y

def fiber_weight (f : Space_1 n → Space_1 n) (y : Space_1 n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (drop_nonpos_of_zero_direction j)).det‖ ^ 2

def weighted_density (ρ : Space_1 n → ℝ) (τ : ℝ) (a w : Space_1 n → ℝ) (y : Space_1 n) : ℝ :=
  sInf ((fun σ => scaled_weight_operator ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def coordinate_pow_mem_of_homogeneous_system (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def invariant_weight_condition_1 (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) : Prop := ∀ U t, Z.evaluation_chart_condition U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (fun ξ => W (ξ, t ξ)) y v

def local_function_bound_1 (Z : SeparatingFormFamily n) (μ : ℝ) (Q : Set (Space_1 n) → Set (Space_1 n) → (Space_1 n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (Space_1 n)) (t : Fin k → Space_1 n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.evaluation_chart_condition (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def invariant_weight_condition (Z : SeparatingFormFamily n) (w : Space_1 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  local_function_bound_1 Z μ fun U _ t c => weight_domain_condition U c fun ξ => w (ξ, t ξ)

def invariant_family_weight_bound (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  local_function_bound_1 Z μ fun _ K t c => ∀ y ∈ K, local_function_bound c (fun ξ => W (ξ, t ξ)) y

def lift_compatibility (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (μ : ℝ) : Prop :=
  local_function_bound_1 Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, exists_bounded_radical_certificate (P *ᵥ v) ≤ mem_weight_subgroup_of_block_diagonal (fun ξ => W (ξ, t ξ)) y v

def independent_embedding_ranges (Z : SeparatingFormFamily n) (a : ℕ) (W : Space_1 n × ℂ → ℝ) {k : ℕ} (h : Fin k → Space_1 n × ℂ → ℂ) : Prop :=
  (∀ i, Z.complex_kernel_condition (h i) ∧ Z.weighted_function_condition a (fun p => W p + Real.log (1 + exists_bounded_radical_certificate p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∑ i, c i * h i p = 0) → c = 0

def continuous_measure_condition_5 : Prop := ∀ (n : ℕ) (L : Space_1 n →L[ℂ] Space_1 n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (drop_nonpos_of_zero_direction j)).det‖ ^ 2

def measure_weight_condition : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : Space_1 n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def invariant_measure_hypothesis : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (U V S : Set (Space_1 n)) (t u : Space_1 n → ℂ), Z.evaluation_chart_condition U t →
  Z.evaluation_chart_condition V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def uniform_weight_bound : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (w ρ : Space_1 n → ℝ), IsOpen Ω → analytic_weight_condition_2 Ω w → LipschitzCutoff ρ →
  ∀ (y : Space_1 n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : Space_1 n × ℝ => scaled_weight_operator ρ p.2 w p.1) (y, s)

def invariant_set_condition : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (w ρ : Space_1 n → ℝ), IsOpen Ω → admissible_weight_1 Ω w → LipschitzCutoff ρ →
  ∀ (y : Space_1 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ mem_weight_subgroup_of_block_diagonal (fun p : Space_1 n × ℂ => scaled_weight_operator ρ ‖p.2‖ w p.1) (y, s) v

def measure_integral_condition_3 : Prop := ∀ (n : ℕ) (Ω : Set (Space_1 n)) (w ρ : Space_1 n → ℝ) (c : ℝ), IsOpen Ω → admissible_weight_1 Ω w → LipschitzCutoff ρ →
  weight_domain_condition Ω c w → ∀ (y : Space_1 n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, mem_weight_subgroup_of_block_diagonal (fun p : Space_1 n × ℂ => scaled_weight_operator ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def continuous_measure_condition_6 : Prop := ∀ (n : ℕ) (U : Set (Space_1 n)) (a : Space_1 n → ℝ) (G : Space_1 n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    mem_weight_subgroup_of_block_diagonal (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      mem_weight_subgroup_of_block_diagonal (fun p : Space_1 n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def continuous_weight_condition : Prop := ∀ (n : ℕ) (Ω U : Set (Space_1 n)) (w ρ a : Space_1 n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  admissible_weight_1 Ω w → LipschitzCutoff ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, mem_weight_subgroup_of_block_diagonal a y v ≤ 0) →
  ContDiffOn ℝ ∞ (weighted_density ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ mem_weight_subgroup_of_block_diagonal (weighted_density ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → weighted_density ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, weight_domain_condition Ω c w → local_function_bound (c / 2 ^ n) (weighted_density ρ τ a w) y

def invariant_measure_condition : Prop := ∀ (n N e b : ℕ) (Z : SeparatingFormFamily n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space_1 n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e) → Z.differential_weight_condition w →
  (∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + a * Real.log (1 + exists_bounded_radical_certificate p.1) - b * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p))) → invariant_weight_condition Z w μ →
  ∃ (W : Space_1 n × ℂ → ℝ) (A' : ℝ), invariant_weight_condition_1 Z W ∧ invariant_family_weight_bound Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.homogeneous_system_of_integral_extension, W p ≤ A' + (a + τ) * Real.log (1 + exists_bounded_radical_certificate p.1) - b * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p))

def measure_growth_condition : Prop := ∀ (n : ℕ) (f : Space_1 n → ℝ) (y : Space_1 n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  local_function_bound c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, exists_bounded_radical_certificate (P *ᵥ v) ≤ mem_weight_subgroup_of_block_diagonal f z v

def global_valuation_bound : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (μ : ℝ), 0 < n → invariant_weight_condition_1 Z W → invariant_family_weight_bound Z W μ →
  lift_compatibility Z W (μ / 4)

def derivative_continuity_condition : Prop := ∀ (n : ℕ) (K : Set (Space_1 n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → Space_1 n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def measure_comparison_condition_4 : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (coordinate_pow_mem_of_homogeneous_system ε) ∧ (∀ x ≥ 0, coordinate_pow_mem_of_homogeneous_system ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (Space_1 n)) (W : Space_1 n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : Space_1 n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * exists_bounded_radical_certificate (P *ᵥ v) ≤ mem_weight_subgroup_of_block_diagonal W ξ v) →
      admissible_weight_3 U fun ξ => W ξ + N * coordinate_pow_mem_of_homogeneous_system ε (exists_bounded_radical_certificate (P *ᵥ (ξ - y)))

def analytic_matrix_family_condition (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (Space_1 n)) (t : Fin k → Space_1 n → ℂ)
    (y : Fin k → Space_1 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.evaluation_chart_condition (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | exists_bounded_radical_certificate (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * exists_bounded_radical_certificate (P i *ᵥ v) ≤ mem_weight_subgroup_of_block_diagonal (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def uniform_measure_bound_1 : Prop := ∀ (n k : ℕ) (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (U : Fin k → Set (Space_1 n))
  (t : Fin k → Space_1 n → ℂ) (y : Fin k → Space_1 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), invariant_weight_condition_1 Z W →
  analytic_matrix_family_condition Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.differential_weight_condition w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * coordinate_pow_mem_of_homogeneous_system ε (exists_bounded_radical_certificate (P i *ᵥ (ξ - y i)))

def measure_estimate : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ a : ℕ, ∀ (U : Set (Space_1 n)) (t : Space_1 n → ℂ) (y₀ : Space_1 n)
  (r : ℝ), Z.evaluation_chart_condition U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space_1 n × ℂ → ℝ) (g : Space_1 n → ℂ),
    Z.differential_weight_condition w → analytic_on_domain_1 (ball y₀ r) g → ∃ h, Z.complex_kernel_condition h ∧
      Z.weighted_function_condition a (fun p => w p + Real.log (1 + exists_bounded_radical_certificate p.1)) h ∧ ∀ V u, Z.evaluation_chart_condition V u →
        paired_integrals_eq_diagonal V (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + exists_bounded_radical_certificate ξ)) ≤
          C * paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + exists_bounded_radical_certificate ξ))

def dedekind_domain_extension_condition : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ a : ℕ, ∀ (k : ℕ) (W : Space_1 n × ℂ → ℝ)
  (U : Fin k → Set (Space_1 n)) (t : Fin k → Space_1 n → ℂ) (y : Fin k → Space_1 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    invariant_weight_condition_1 Z W → analytic_matrix_family_condition Z W U t y P → ∃ h : Fin k → Space_1 n × ℂ → ℂ, independent_embedding_ranges Z a W h

def valued_field_condition_1 : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (μ : ℝ), invariant_weight_condition_1 Z W → lift_compatibility Z W μ →
  ∀ᶠ m : ℕ in atTop, invariant_weight_condition_1 Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (Space_1 n))
    (t : Fin k → Space_1 n → ℂ) (y : Fin k → Space_1 n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      analytic_matrix_family_condition Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def measure_comparison_condition_1 : Prop := ∀ (n N e b : ℕ) (Z : SeparatingFormFamily n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space_1 n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e) → Z.differential_weight_condition w →
  (∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + a * Real.log (1 + exists_bounded_radical_certificate p.1) - b * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p))) → invariant_weight_condition Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖eval_nested_mv_polynomial (S i) p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def measure_regularity_condition : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (w : Space_1 n × ℂ → ℝ) (η : Space_1 n × ℂ → Space_1 n) (Q : Set (Space_1 n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.homogeneous_system_of_integral_extension → (∀ j, Z.complex_kernel_condition fun p => η p j) →
  (∀ U t, Z.evaluation_chart_condition U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    weighted_local_condition (κ * fiber_weight (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → invariant_weight_condition Z w (κ * (volume Q).toReal / 4)

def continuous_measure_condition_7 : Prop := BoxMeasureSpace → invariant_measure_hypothesis
def continuous_integral_condition_13 : Prop := matrix_analyticity_hypothesis → analytic_differential_hypothesis_1 → uniform_weight_bound → invariant_set_condition
def continuous_integrability_condition : Prop := matrix_analyticity_hypothesis → analytic_derivative_condition_16 → analytic_map_regularity → uniform_weight_bound → measure_integral_condition_3
def continuous_measure_bound : Prop := matrix_analyticity_hypothesis → analytic_function_regularity → uniform_weight_bound → invariant_set_condition → measure_integral_condition_3 → continuous_measure_condition_6 → continuous_weight_condition
def continuous_integral_bound : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_derivative_condition_16 → analytic_function_regularity → BoxMeasureSpace → invariant_measure_hypothesis → continuous_weight_condition → invariant_measure_condition
def continuous_average_condition : Prop := matrix_analyticity_hypothesis → analytic_differential_condition_18 → measure_growth_condition
def global_valuation_bound_of_integrality : Prop := measure_growth_condition → global_valuation_bound
def derivative_map_condition : Prop := continuous_measure_condition_5 → measure_weight_condition → derivative_continuity_condition
def continuous_measure_estimate : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → measure_comparison_condition_4
def continuous_integral_estimate : Prop := invariant_measure_hypothesis → measure_comparison_condition_4 → uniform_measure_bound_1
def continuous_family_condition_10 : Prop := matrix_analyticity_hypothesis → analytic_map_measure_condition → analytic_derivative_condition_16 → analytic_rank_condition_2 → BoxMeasureSpace → differential_measure_condition_7 → measure_estimate
def formal_derivative_reduction : Prop := analytic_map_measure_condition → measure_weight_condition → uniform_measure_bound_1 → measure_estimate → dedekind_domain_extension_condition
def continuous_measure_comparison : Prop := derivative_continuity_condition → valued_field_condition_1
def continuous_integral_comparison : Prop := analytic_measure_condition → differential_measure_predicate → invariant_measure_condition → global_valuation_bound → valued_field_condition_1 → dedekind_domain_extension_condition →
  measure_comparison_condition_1
def continuous_approximation_condition : Prop := analytic_map_measure_condition → BoxMeasureSpace → continuous_measure_condition_5 → measure_regularity_condition

end w_arith.Brody_1
