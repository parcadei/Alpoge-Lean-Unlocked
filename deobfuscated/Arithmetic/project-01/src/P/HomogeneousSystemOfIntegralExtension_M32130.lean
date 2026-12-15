import P.Space_M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w_arith.Hyperbolic_1

variable {n : ℕ}

def eval_nested_mv_polynomial (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : Space_1 n × ℂ) : ℂ := S.eval₂ (MvPolynomial.eval p.1) p.2

structure SeparatingFormFamily (n : ℕ) where
  eqn : Polynomial (MvPolynomial (Fin n) ℂ)
  scaled_ball_mean_le_integral : MvPolynomial (Fin n) ℂ
  monic : eqn.Monic
  degree_pos : 0 < eqn.natDegree
  period_discriminant_ne_zero : scaled_ball_mean_le_integral ≠ 0
  exists_integer_of_power_basis_exists_root : ∃ a b, a * eqn + b * eqn.derivative = Polynomial.C scaled_ball_mean_le_integral

namespace SeparatingFormFamily
variable (Z : SeparatingFormFamily n)

def homogeneous_system_of_integral_extension : Set (Space_1 n × ℂ) := {p | eval_nested_mv_polynomial Z.eqn p = 0 ∧ MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ≠ 0}

def evaluation_chart_condition (U : Set (Space_1 n)) (t : Space_1 n → ℂ) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ t U ∧ ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.homogeneous_system_of_integral_extension

def complex_kernel_condition (h : Space_1 n × ℂ → ℂ) : Prop := ∀ U t, Z.evaluation_chart_condition U t → DifferentiableOn ℂ (fun ξ => h (ξ, t ξ)) U

def field_tower_derivation_property_of_uniformity (a : ℕ) (ξ : Space_1 n) : ℝ := (‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ / (2 + exists_bounded_radical_certificate ξ) ^ a) ^ a

def differential_weight_condition (w : Space_1 n × ℂ → ℝ) : Prop :=
  ∀ U t, Z.evaluation_chart_condition U t → analytic_weight_condition_2 U (fun ξ => w (ξ, t ξ)) ∧ admissible_weight_3 U fun ξ => w (ξ, t ξ)

def weight_regularity (w : Space_1 n × ℂ → ℝ) : Prop := ∀ U t, Z.evaluation_chart_condition U t → analytic_weight_condition_2 U (fun ξ => w (ξ, t ξ)) ∧
  ∀ y ∈ U, ∃ r > 0, ∃ c > 0, weight_domain_condition (ball y r) c fun ξ => w (ξ, t ξ)

def weighted_function_condition (a : ℕ) (w : Space_1 n × ℂ → ℝ) (h : Space_1 n × ℂ → ℂ) : Prop := ∃ B : NNReal, ∀ U t, Z.evaluation_chart_condition U t →
  paired_integrals_eq_diagonal U (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖h (ξ, t ξ)‖ ^ 2) (fun ξ => w (ξ, t ξ)) ≤ B

def tangent_minor_cross_identity {ι : Type} (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (p : Space_1 n × ℂ) : ι → ℂ :=
  fun i => eval_nested_mv_polynomial (S i) p / MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e

end SeparatingFormFamily

def BoxMeasureSpace : Prop := ∀ (n N e : ℕ) (Z : SeparatingFormFamily n) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)),
  Z.homogeneous_system_of_integral_extension.Nonempty ∧ (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ U t, Z.evaluation_chart_condition U t → p.1 ∈ U → t p.1 = p.2 → ∀ᶠ q in 𝓝[Z.homogeneous_system_of_integral_extension] p, t q.1 = q.2) ∧
  ∀ᶠ a : ℕ in atTop, ∀ p ∈ Z.homogeneous_system_of_integral_extension, Z.field_tower_derivation_property_of_uniformity a p.1 ≤ 1 ∧ ‖p.2‖ ≤ (2 + exists_bounded_radical_certificate p.1) ^ a ∧ ∃ t, Z.evaluation_chart_condition (ball p.1 (Z.field_tower_derivation_property_of_uniformity a p.1)) t ∧
    t p.1 = p.2 ∧ ∀ ξ ∈ ball p.1 (Z.field_tower_derivation_property_of_uniformity a p.1), ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.scaled_ball_mean_le_integral‖ ∧
      ‖Z.tangent_minor_cross_identity S e (ξ, t ξ) - Z.tangent_minor_cross_identity S e p‖ ≤ 1 / 2

def differential_measure_condition_7 : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ (Ω : Set (Space_1 (n + 1))) (root : Space_1 (n + 1) → ℂ) (a : ℕ),
  domain_condition Ω ∧ DifferentiableOn ℂ root Ω ∧ (∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.homogeneous_system_of_integral_extension ∧ ‖q 0 - root q‖ ≤ 1) ∧
    ∀ p ∈ Z.homogeneous_system_of_integral_extension, ∀ s : ℂ, ‖s - p.2‖ ^ 2 < Z.field_tower_derivation_property_of_uniformity a p.1 → Fin.cons s p.1 ∈ Ω ∧ root (Fin.cons s p.1) = p.2

def differential_measure_condition_2 : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ a : ℕ, ∀ (U : Set (Space_1 n)) (t : Space_1 n → ℂ) (y₀ : Space_1 n)
  (r : ℝ), Z.evaluation_chart_condition U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : Space_1 n × ℂ → ℝ) (l : ℝ) (g : Space_1 n → ℂ),
    Z.differential_weight_condition w → 0 < l → analytic_on_domain_1 (ball y₀ r) g → ∃ h, Z.complex_kernel_condition h ∧
      Z.weighted_function_condition a (fun p => w p + l * Real.log (1 + exists_bounded_radical_certificate p.1)) h ∧
      ENNReal.ofReal l * paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => ‖g ξ - h (ξ, t ξ)‖ ^ 2)
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ)) ≤
        C * paired_integrals_eq_diagonal (ball y₀ r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j))
          (fun ξ => w (ξ, t ξ) + l * Real.log (1 + exists_bounded_radical_certificate ξ))

def differential_measure_predicate : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ e : ℕ, ∀ h, Z.complex_kernel_condition h →
  (∃ (B : ℝ) (a : ℕ), ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖h p‖ ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ a) → ∃ S : Polynomial (MvPolynomial (Fin n) ℂ),
    S.natDegree < Z.eqn.natDegree ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S p = MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ e * h p

def differential_measure_bound_1 : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (w : Space_1 n × ℂ → ℝ), 0 < n → Z.weight_regularity w → ∃ a : ℕ,
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (h : Fin k → Space_1 n × ℂ → ℂ), C * τ * m ^ n ≤ k ∧
    (∀ i, Z.complex_kernel_condition (h i) ∧ Z.weighted_function_condition a (fun p => m * w p + τ * m * Real.log (1 + exists_bounded_radical_certificate p.1)) (h i)) ∧
      ∀ c : Fin k → ℂ, (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∑ i, c i * h i p = 0) → c = 0

def analytic_measure_condition : Prop := ∀ (n N e a : ℕ) (Z : SeparatingFormFamily n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)),
  X 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e) → ∃ E E' : ℕ, ∀ (h : Space_1 n × ℂ → ℂ) (w : Space_1 n × ℂ → ℝ) (i j : ℕ) (A : ℝ),
    Z.complex_kernel_condition h → Z.weighted_function_condition a w h →
    (∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + j * Real.log (1 + exists_bounded_radical_certificate p.1) - i * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p))) → ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
      ‖MvPolynomial.eval p.1 Z.scaled_ball_mean_le_integral ^ E * h p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ i ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ (j + E')

def differential_measure_condition_8 : Prop := ∀ (n N e b : ℕ) (Z : SeparatingFormFamily n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : Space_1 n × ℂ → ℝ) (a A : ℝ), 0 < n → 0 ≤ a → X 0 = Polynomial.C (Z.scaled_ball_mean_le_integral ^ e) → Z.weight_regularity w →
  (∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + a * Real.log (1 + exists_bounded_radical_certificate p.1) - b * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p))) →
  ∀ C : NNReal, ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ E : ℕ, ∀ᶠ m : ℕ in atTop,
    ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)), C * τ * m ^ n ≤ k ∧ LinearIndependent ℂ S ∧
      ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ p ∈ Z.homogeneous_system_of_integral_extension,
        ‖eval_nested_mv_polynomial (S i) p‖ ^ 2 * exists_bounded_radical_certificate (Z.tangent_minor_cross_identity X e p) ^ (b * m) ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ (⌈m * (a + τ)⌉₊ + E)

end w_arith.Hyperbolic_1
