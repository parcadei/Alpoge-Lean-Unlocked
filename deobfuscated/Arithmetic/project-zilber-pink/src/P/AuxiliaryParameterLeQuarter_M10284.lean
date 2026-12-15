module
public import P.PrimeFamilyEstimate_M49943
public import P.NumberFieldCoordinateConditions_M14197
public import P.AuxiliaryParameterLeQuarter_M40322

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.invariant_set_valuation_extension_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem family_bound_of_uniform_bound {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (haS : ∀ i μ, (a i μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    prime_family_estimate ω S n (fun _ (_ : Unit) => a) :=
  ⟨fun _ _ => ⟨fun _ => ha, fun _ => haS⟩, by simpa using hS, hn⟩

theorem auxiliary_parameter_le_quarter_1 {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    (exists_uniform_auxiliary_parameters γ e N i μ : ℝ) ≤ N / 4 := by
  simp only [exists_uniform_auxiliary_parameters]
  rw [Real.coe_toNNReal _ (RealMeasure_1.auxiliary_parameter_nonneg _ _ _ _)]
  exact RealMeasure_1.auxiliary_parameter_le_quarter_1 (hγ μ) he N i

theorem auxiliary_family_nonnegative {γ : ℝ → ℝ} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N n : ℕ}
    (hz : ∀ i, n ≤ i → ∀ μ, exists_uniform_auxiliary_parameters γ e N i μ = 0) : nonnegative_function_family_bound n (exists_uniform_auxiliary_parameters γ e N) := by
  refine ⟨fun i => (RealMeasure_1.measurable_auxiliary_parameter h_le_3720 e N i).real_toNNReal, ⟨(N : ℝ≥0) / 4, fun i μ => ?_⟩,
    fun i μ => ?_, fun i hi => funext (hz i hi)⟩
  · rw [← NNReal.coe_le_coe]
    push_cast
    exact auxiliary_parameter_le_quarter_1 hγ he N i μ
  · exact Real.toNNReal_le_toNNReal (RealMeasure_1.auxiliary_parameters_antitone he N (Nat.le_succ i))

theorem mul_log_prime_le_encoding_size {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} (hS : 1 ≤ S) {n q : ℕ} (hq : EncodingSizeBounds ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨exh_100, hei_109⟩ := hq ()
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have h4 : (P : ℝ) ^ n ≤ q := by
    have : (1 : ℝ) ≤ 4 * S ^ 20 := by nlinarith [one_le_pow₀ (n := 20) hS]
    nlinarith [hei_109 P hP, pow_pos (lt_of_lt_of_le one_pos hP1) n]
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (lt_of_lt_of_le one_pos hP1) n
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hpos h4
    _ ≤ S := exh_100

theorem encoding_size_bounds_of_le {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {j n q : ℕ} (hjn : j ≤ n) (hq : EncodingSizeBounds ω S n (fun _ : Unit => q)) :
    EncodingSizeBounds ω S j (fun _ : Unit => q) := by
  intro α
  obtain ⟨exh_100, hei_109⟩ := hq α
  refine ⟨exh_100, fun P hP => le_trans ?_ (hei_109 P hP)⟩
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hS : (0 : ℝ) ≤ 4 * S ^ 20 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 hjn) (by norm_num)) (by positivity)

theorem encoding_bounds_interpolate {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n q₀ q q₁ : ℕ} (h₀ : EncodingSizeBounds ω S n (fun _ : Unit => q₀))
    (h₁ : EncodingSizeBounds ω S n (fun _ : Unit => q₁)) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : 0 < q) :
    EncodingSizeBounds ω S n (fun _ : Unit => q) := by
  intro α
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hq₁)) (h₁ α).1,
    fun P hP => le_trans ((h₀ α).2 P hP) (by exact_mod_cast hq₀)⟩

theorem family_bound_comp_monotone {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F)
    (hF0 : F 0 = 0) (h_monic_9 : Measurable F) : nonnegative_function_family_bound n (fun i μ => F (a i μ)) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => h_monic_9.comp (hm i), ⟨F B, fun i μ => hF (hB i μ)⟩, fun i μ => hF (hd i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hF0]

theorem nonnegative_family_bound_add_3 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) :
    nonnegative_function_family_bound n (fun i μ => a i μ + b i μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  obtain ⟨hm', ⟨B', hB'⟩, hd', hz'⟩ := hb
  refine ⟨fun i => (hm i).add (hm' i), ⟨B + B', fun i μ => add_le_add (hB i μ) (hB' i μ)⟩,
    fun i μ => add_le_add (hd i μ) (hd' i μ), fun i hi => ?_⟩
  funext μ
  simp [hz i hi, hz' i hi]

theorem interval_family_nonnegative (j : ℕ) (lo hi : ℝ) : nonnegative_function_family_bound j (bal_100 j (Set.Ioc lo hi)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold bal_100
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold bal_100
    split_ifs
    · by_cases hμ : μ ∈ Set.Ioc lo hi <;> simp [Set.indicator_apply, hμ]
    · simp
  · unfold bal_100
    by_cases h : m + 1 < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact zero_le
  · funext μ
    unfold bal_100
    rw [if_neg (by omega)]

end com_125.invariant_set_valuation_extension_condition
