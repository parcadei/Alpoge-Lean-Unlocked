module

public import P.EvalValuationSubringCompatibility_M82553

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

private theorem truncated_weight_eq {r : ℕ} (f : ℝ → ℝ≥0) (i : Fin (r + 1)) (m : ℕ) (μ : ℝ) :
    sign_order_data r r f i m μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) := by
  simp only [sign_order_data, com_125.Cone.pri_103, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

private theorem sign_order_of_uniform_bound {r n : ℕ} (hrn : r ≤ n) {f : ℝ → ℝ≥0} (hf : Measurable f) (a : ℝ≥0)
    (period_pairing_add_left_1 : ∀ μ, f μ ≤ a) : sign_order_condition_1 n (sign_order_data r r f) := by
  intro i
  refine ⟨fun m => ?_, ⟨r * a, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · rw [show sign_order_data r r f i m = fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * (if m < r then f μ else 0) from
      funext (truncated_weight_eq f i m)]
    by_cases h : m < r
    · simp only [h, ↓reduceIte]
      exact measurable_const.mul hf
    · simp only [h, ↓reduceIte]
      exact measurable_const
  · rw [truncated_weight_eq]
    refine mul_le_mul' (by exact_mod_cast Nat.sub_le r i) ?_
    split_ifs
    · exact period_pairing_add_left_1 μ
    · exact zero_le
  · rw [truncated_weight_eq, truncated_weight_eq]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [truncated_weight_eq]
    have h : ¬ m < r := by omega
    simp [h]

private theorem diagonal_sign_denominator_growth (p : ℕ) {r : ℕ} (f : ℝ → ℝ≥0) : denominator_growth_condition p (sign_order_data r r f) := by
  intro i j μ _
  rw [truncated_weight_eq, truncated_weight_eq]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  exact_mod_cast (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega :
    r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ))

theorem normalized_weight_sign_order {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {𝒥 : Set ℝ} (h_arg_1708 : MeasurableSet 𝒥)
    (a : ℝ≥0) (k : ℕ) :
    sign_order_condition_1 n (sign_order_data r r (localized_weight a k 𝒥)) ∧ denominator_growth_condition p (sign_order_data r r (localized_weight a k 𝒥)) ∧
      sign_order_condition_1 n (sign_order_data r r (interval_weight a k 𝒥)) ∧ denominator_growth_condition p (sign_order_data r r (interval_weight a k 𝒥)) ∧
      sign_order_weight_condition p (fun μ => ((k : ℝ) * μ).toNNReal) (sign_order_data r r (localized_weight a k 𝒥)) ∧
      (k = 0 → sign_order_data r r (localized_weight a k 𝒥) = 0) ∧
      sign_order_data r r (localized_weight a k 𝒥) + sign_order_data r r (interval_weight a k 𝒥) = a • sign_order_data r r (𝒥.indicator fun _ => (1 : ℝ≥0)) ∧
      Measurable (localized_weight a k 𝒥) ∧ Measurable (interval_weight a k 𝒥) := by
  classical
  have commute_adjoin_of_commute_pow : Measurable (localized_weight a k 𝒥) :=
    (measurable_const.min (measurable_const.mul measurable_id).real_toNNReal).indicator h_arg_1708
  have hrm : Measurable (interval_weight a k 𝒥) :=
    (measurable_const.sub (measurable_const.mul measurable_id).real_toNNReal).indicator h_arg_1708
  have hca : ∀ μ, localized_weight a k 𝒥 μ ≤ a := by
    intro μ
    rw [localized_weight, Set.indicator_apply]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have h_loc_24255 : ∀ μ, localized_weight a k 𝒥 μ ≤ ((k : ℝ) * μ).toNNReal := by
    intro μ
    rw [localized_weight, Set.indicator_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le
  have hra : ∀ μ, interval_weight a k 𝒥 μ ≤ a := by
    intro μ
    rw [interval_weight, Set.indicator_apply]
    split_ifs
    · exact tsub_le_self
    · exact zero_le
  refine ⟨sign_order_of_uniform_bound hrn commute_adjoin_of_commute_pow a hca, diagonal_sign_denominator_growth p _, sign_order_of_uniform_bound hrn hrm a hra, diagonal_sign_denominator_growth p _, ?_, ?_, ?_,
    commute_adjoin_of_commute_pow, hrm⟩
  · intro i j μ _
    rw [truncated_weight_eq, truncated_weight_eq]
    have hi : r - ((i.castSucc : Fin (r + 1)) : ℕ) = r - ((i.succ : Fin (r + 1)) : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact h_loc_24255 μ
    · exact zero_le
  · rintro rfl
    funext i j μ
    rw [truncated_weight_eq]
    simp [localized_weight, min_eq_right (zero_le : (0 : ℝ≥0) ≤ a)]
  · funext i j μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [truncated_weight_eq, truncated_weight_eq, truncated_weight_eq]
    have key : localized_weight a k 𝒥 μ + interval_weight a k 𝒥 μ = a * 𝒥.indicator (fun _ => (1 : ℝ≥0)) μ := by
      by_cases h : μ ∈ 𝒥
      · simp only [localized_weight, interval_weight, Set.indicator_of_mem h, mul_one]
        rw [add_comm]
        exact tsub_add_min
      · simp [localized_weight, interval_weight, h]
    split_ifs
    · rw [← mul_add, key]
      ring
    · simp

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
