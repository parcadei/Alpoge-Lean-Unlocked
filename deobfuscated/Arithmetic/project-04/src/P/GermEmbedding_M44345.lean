import P.Value_M39369
import P.CoordinatePowMemOfHomogeneousSystem_M62750
import P.ConjugateDualListCriterion_M56369

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace w_arith.Brody_1
open Hyperbolic_1 Hyperbolic_1.Log_1 V.EffectiveForm_1

def analytic_measure_condition_13 : Prop := ∀ (N n : ℕ) (C : Log_1.ConeMatrixWitness N n) (φ : Space_1 N → ℝ) (x : Space_1 N) (D : ℝ)
  (g : Space_1 N ≃ₗ[ℂ] Space_1 N) (c : Fin n → Space_1 C.R), C.field_point_and_mordell_bounds 0 φ → x ∈ C.paired_bounds_of_parity_reduction → C.toPair.integer_parameter_condition 0 x →
  (∀ X, C.toPair.local_series_growth X → X 0 = x → measurable_fiber_integral_sum (g x) (g (deriv X 0)) ≤ D) → C.Dua_100 x c →
    sum_100 (Fin.cons (g x) fun j => g (coordinate_representation_binop C.field x (c j)) : Fin (n + 1) → Space_1 N) ≤
      exists_bounded_radical_certificate (g x) ^ (n + 1) * Real.exp (D + C.box_approximation_bound 0 φ x c)

def analytic_integral_bound : Prop := ∀ (N n : ℕ) (C : Log_1.ConeMatrixWitness N n) (φ : Space_1 N → ℝ) (x : Space_1 N) (L : ℝ)
  (P : Space_1 N →L[ℂ] Space_1 n) (c : Fin n → Space_1 C.R), C.field_point_and_mordell_bounds 0 φ → x ∈ C.paired_bounds_of_parity_reduction → C.toPair.integer_parameter_condition 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.local_series_growth X → X 0 = x → exists_bounded_radical_certificate (P (deriv X 0)) ≤ L) → C.Dua_100 x c →
    ‖(Matrix.of fun j => P (coordinate_representation_binop C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.box_approximation_bound 0 φ x c)

def analytic_measure_estimate : Prop := ∀ (N n : ℕ) (C : Log_1.ConeMatrixWitness N n) (U : Set (Space_1 n)) (χ : Space_1 n → Space_1 N)
  (c : Space_1 n → Fin n → Space_1 C.R) (g : Space_1 n → ℂ) (w : Space_1 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.IntegralDifferentialBasis (χ t) (first_jet_vectors χ t) ∧ C.Dua_100 (χ t) (c t) ∧
    (∀ j, coordinate_representation_binop C.field (χ t) (c t j) = fderiv ℂ χ t (drop_nonpos_of_zero_direction j)) ∧ g t ≠ 0 ∧
    w t = C.box_approximation_bound 0 (C.specialize_arithmetic_bound 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.field_point_and_mordell_bounds 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, weighted_local_condition (Real.exp (C.box_approximation_bound 0 (C.specialize_arithmetic_bound 0) (χ t) (c t))) w t

def local_chart_bound {N n : ℕ} (C : Pair N n) (η : Space_1 N → Space_1 n) (L : ℝ) (x : Space_1 N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.local_series_growth X → X 0 = x → exists_bounded_radical_certificate (fderiv ℂ η x (deriv X 0)) ≤ L

def analytic_measure_condition_5 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : SeparatingFormFamily n) (u : Log_1.ConePolynomialData C Z),
  0 < n → (∀ p ∈ Z.homogeneous_system_of_integral_extension, ∃ D, ∀ᶠ x in 𝓝 (Z.tangent_minor_cross_identity u.num 1 p), C.analytic_growth_at_point x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval p.1 h ≠ 0 → C.integer_parameter_condition 0 (Z.tangent_minor_cross_identity u.num 1 p)) →
  ∃ (w : Space_1 n × ℂ → ℝ) (A : ℝ), Z.differential_weight_condition w ∧ (∀ p ∈ Z.homogeneous_system_of_integral_extension, w p ≤ A + 1 * Real.log (1 + exists_bounded_radical_certificate p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (exists_bounded_radical_certificate (Z.tangent_minor_cross_identity u.num 1 p))) ∧
    ∀ (η : Space_1 (M + 1) → Space_1 n) (L : ℝ) U t, 0 < L → Z.evaluation_chart_condition U t →
      (∀ ξ ∈ U, local_chart_bound C η L (Z.tangent_minor_cross_identity u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        weighted_local_condition ((3 * L ^ n)⁻¹ * fiber_weight (fun ζ => η (Z.tangent_minor_cross_identity u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def analytic_measure_estimate_1 : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (Space_1 (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → has_negligible_height S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.paired_bounds_of_parity_reduction, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.homogeneous_system_of_integral_extension, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.paired_bounds_of_parity_reduction, eval x (a₀ 0) ≠ 0 → exists_bounded_radical_certificate (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    local_chart_bound C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def GermEmbedding : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : Space_1 n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def analytic_measure_growth_condition (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ Bounded_1 g (H b)) → ∃ h_loc_230 : Space_1 n, ∀ η ∈ ball h_loc_230 (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def analytic_measure_condition_9 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → analytic_derivative_condition_3 → Log_1.DifferentialExactnessHypotheses → Log_1.analytic_pointwise_lower_bound → analytic_measure_condition_13
def analytic_integrability_condition : Prop := PrimeFamilyEstimates → analytic_section_differentiability_condition → analytic_derivative_condition_3 → analytic_measure_condition_13 → analytic_integral_bound
def analytic_integral_bound_1 : Prop := matrix_analyticity_hypothesis → PrimeFamilyEstimates → analytic_section_differentiability_condition → bombieri_lang_height_hypothesis → Log_1.DifferentialExactnessHypotheses → Log_1.bombieri_lang_height_condition_3 → Log_1.bombieri_lang_height_condition_10 →
  analytic_measure_estimate
def analytic_measure_estimate_3 : Prop := analytic_map_measure_condition → PrimeFamilyEstimates → analytic_differential_condition_18 → analytic_derivative_condition_3 → Log_1.local_section_derivative_bound → Log_1.bombieri_lang_height_condition_3 →
  Log_1.analytic_pointwise_lower_bound → Log_1.local_analytic_weight_condition → analytic_integral_bound → analytic_measure_estimate → analytic_measure_condition_5
def measurable_analytic_family : Prop := PrimeFamilyEstimates → analytic_measure_estimate_1
def analytic_average_condition : Prop := ∀ G G', Lift G G' → analytic_measure_growth_condition G'

end w_arith.Brody_1
