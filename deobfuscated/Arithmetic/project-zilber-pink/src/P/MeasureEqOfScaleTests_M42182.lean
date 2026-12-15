module

public import P.NormKroneckerEqMul_M44995
import P.AevalMemAdjoinOfCoeffMem_M87349
import P.CountableExceptionalMeasureScales_M28602
import P.Closed_M70671

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime]
theorem measure_eq_of_scale_tests {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (galois_weight_type.const (p := p) l).galois_weight_expression m =
      (galois_weight_type.const (p := p) l).galois_weight_expression m') : m = m' :=
  ContinuousMeasure_7.measure_eq_of_scale_tests h h' e
theorem countable_exceptional_measure_scales (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬measure_scale_condition p m l}.Countable :=
  ContinuousMeasure_7.countable_exceptional_measure_scales m
theorem galois_weight_of_admissible_scale (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : measure_scale_condition p m l) (γ : galois_weight_type (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((galois_weight_type.const l).add (γ.smul ε)).galois_weight_expression m +
      ((galois_weight_type.const l).galois_weight_pairing (γ.smul ε)).galois_weight_expression m -
      2 * (galois_weight_type.const (p := p) l).galois_weight_expression m) / ε) (𝓝[>] 0) (𝓝 0) :=
  ContinuousMeasure_7.galois_weight_of_admissible_scale m h hl γ
theorem measure_bound_of_interval_support (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : galois_weight_type (p := p) → galois_weight_type (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.galois_weight_pairing γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((galois_weight_type.const l).root_enumeration_certificate_at_scale_1.add (galois_weight_type.const l).galois_weight_kernel) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => ContinuousMeasure_7.Closed_1.integral_polynomial_extension_lemma ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end Ari_102.PrimeLocalAnalysis
