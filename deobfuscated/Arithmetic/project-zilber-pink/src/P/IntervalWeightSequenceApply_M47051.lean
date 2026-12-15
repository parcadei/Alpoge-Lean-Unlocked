module
public import P.ProjectiveScalarExtension_M37276

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasure_13
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ}

theorem local_measure_tendsto_zero (hUI : U ⊆ ima_100 p) : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by
  funext μ
  by_cases hμ : μ ∈ U
  · simp [com_125.mat_100, Set.indicator_of_mem (hUI hμ)]
  · simp [com_125.mat_100, recursive_weight_bound, Set.indicator_apply, hμ]

theorem local_profile_smul (c : ℝ≥0) (γ : ℝ → ℝ≥0) : com_125.mat_100 p (c • γ) = c • com_125.mat_100 p γ := by
  funext μ
  by_cases hμ : μ ∈ ima_100 p <;> simp [com_125.mat_100, Set.indicator_apply, hμ]

theorem smul_prime_profile_pairing (a b : ℝ≥0) (γ γ' : ℝ → ℝ≥0) : pri_101 p (a • γ) (b • γ') = a * b * pri_101 p γ γ' := by
  unfold pri_101
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem pairing_rescale (hUI : U ⊆ ima_100 p) (n : ℕ) {f g : ℕ → ℝ → ℝ≥0} (cf cg : ℕ → ℝ≥0) (hf : ∀ i, f i = cf i • recursive_weight_bound U)
    (hg : ∀ i, g i = cg i • recursive_weight_bound U) :
    sum_100 p n f g = (∑ i ∈ Finset.range n, (cf i * cg i : ℝ)) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
  unfold sum_100
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf, hg, local_profile_smul, local_profile_smul, local_measure_tendsto_zero hUI, smul_prime_profile_pairing]

theorem sum_piecewise_range (A B : ℝ) {m n : ℕ} (hm : m < n) :
    ∑ i ∈ Finset.range n, (if i < m then A else if i = m then B else 0) = m * A + B := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - m - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl]
    have : ∑ i ∈ Finset.range m, (if i < m then A else if i = m then B else 0) = ∑ _i ∈ Finset.range m, A :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem recursive_weight_measurable_and_le (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    Measurable (recursive_weight_bound U) ∧ ∀ μ, recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
  refine ⟨measurable_real_toNNReal.indicator hU, fun μ => ?_⟩
  by_cases hμ : μ ∈ U
  · have h := (hUI hμ).2
    simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    push_cast
    linarith
  · simp [recursive_weight_bound, hμ]

theorem family_bound_of_antitone (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (cf : ℕ → ℝ≥0)
    (hf : ∀ i, f i = cf i • recursive_weight_bound U) (hc1 : ∀ i, cf i ≤ 1) (h_mem_1416 : ∀ i, cf (i + 1) ≤ cf i)
    (hz : ∀ i, n ≤ i → cf i = 0) : nonnegative_function_family_bound n f := by
  obtain ⟨hmeas, noe_100⟩ := recursive_weight_measurable_and_le hU hUI
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · rw [hf]; exact hmeas.const_smul _
  · rw [hf, Pi.smul_apply, smul_eq_mul]
    calc cf i * recursive_weight_bound U μ ≤ 1 * p := mul_le_mul (hc1 i) (noe_100 μ) (by positivity) zero_le_one
      _ = p := one_mul _
  · rw [hf, hf, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h_mem_1416 i) (by positivity)
  · rw [hf, hz i hi, zero_smul]

theorem sum_truncated_product {m n : ℕ} (hm : m < n) (x₀ x₁ y₀ y₁ : ℝ≥0) :
    ∑ i ∈ Finset.range n, (((if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) : ℝ) *
      ((if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) : ℝ)) = m * ((x₀ : ℝ) * y₀) + (x₁ : ℝ) * y₁ := by
  rw [← sum_piecewise_range ((x₀ : ℝ) * y₀) ((x₁ : ℝ) * y₁) hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem recursive_weight_closed_cutoff (m : ℕ) (i : ℕ) :
    pri_103 (m + 1) (recursive_weight_bound U) i = (if i < m then 1 else if i = m then 1 else 0 : ℝ≥0) • recursive_weight_bound U := by
  unfold pri_103
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h, Nat.lt_succ_of_lt h]
  · simp
  · simp [not_lt.2 h.le, h.ne', show ¬ i < m + 1 by omega]

theorem recursive_weight_open_cutoff (m : ℕ) (i : ℕ) :
    pri_103 m (recursive_weight_bound U) i = (if i < m then 1 else if i = m then 0 else 0 : ℝ≥0) • recursive_weight_bound U := by
  unfold pri_103
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem interval_weight_sequence_apply_1 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    interval_weight_sequence U m ε i = (if i < m then 1 else if i = m then 1 - ε else 0 : ℝ≥0) • recursive_weight_bound U := by
  unfold interval_weight_sequence
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem scale_weight_apply_1 (m : ℕ) (ε : ℝ≥0) (i : ℕ) :
    scale_weight_1 U m ε i = (if i < m then 1 else if i = m then ε else 0 : ℝ≥0) • recursive_weight_bound U := by
  unfold scale_weight_1
  rcases lt_trichotomy i m with h | rfl | h
  · simp [h]
  · simp
  · simp [not_lt.2 h.le, h.ne']

theorem nonnegative_family_of_weight_decomposition (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {m n : ℕ} (hm : m < n) {f : ℕ → ℝ → ℝ≥0}
    (x₁ : ℝ≥0) (hx : x₁ ≤ 1) (hf : ∀ i, f i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • recursive_weight_bound U) :
    nonnegative_function_family_bound n f := by
  refine family_bound_of_antitone hU hUI _ hf (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
  · split_ifs <;> simp [hx]
  · rcases lt_trichotomy (i + 1) m with h | h | h
    · simp [h, show i < m by omega]
    · simp [h, show i < m by omega, hx]
    · simp [not_lt.2 h.le, h.ne']
  · simp [show ¬ i < m by omega, show i ≠ m by omega]

end com_125.Cone.PrimeMeasure_13
