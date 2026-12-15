module
public import P.RationalUltrascale_M24752
public import P.LipschitzCutoff_M63198

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace FiniteExponentialSum_1

theorem ball_sum_eq_interval_indicator (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ∑ i ∈ Finset.Ico i₀ i₁, (g.tendsto_centered_value_log i).indicator (fun _ => (1 : ℝ)) μ =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  induction i₁, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    have hle : ∀ a b : ℝ, a ≤ b → g.β * Real.exp (a * g.η) ≤ g.β * Real.exp (b * g.η) := fun a b hab =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab g.inv_sq_pos.le)) g.beta_condition.le
    have h1 := hle i₀ n (by exact_mod_cast hn)
    have h2 := hle n (n + 1) (by linarith)
    have hu : Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (n * g.η)) ∪ g.tendsto_centered_value_log n =
        Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (((n + 1 : ℕ) : ℝ) * g.η)) := by
      unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; push_cast; exact Set.Ioc_union_Ioc_eq_Ioc h1 h2
    rw [← hu, Set.indicator_union_of_disjoint]
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
    exact Set.Ioc_disjoint_Ioc_of_le le_rfl

theorem ball_interval_indicator (g : FiniteSetWithZeroAndFinset) {i₀ i₁ : ℕ} (h : i₀ ≤ i₁) (μ : ℝ) :
    ((g.ball_pair_weight i₀ i₁ 0 μ : ℝ≥0) : ℝ) =
      (Set.Ioc (g.β * Real.exp (i₀ * g.η)) (g.β * Real.exp (i₁ * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
  rw [← ball_sum_eq_interval_indicator g h]
  simp only [FiniteSetWithZeroAndFinset.ball_pair_weight, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.tendsto_centered_value_log i <;> simp [Set.indicator, hi]

theorem le_floor_log_iff {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) (s : ℤ) :
    s ≤ ⌊Real.log (μ / β) / h⌋ ↔ β * Real.exp (s * h) ≤ μ := by
  rw [Int.le_floor, le_div_iff₀ hh, Real.le_log_iff_exp_le (div_pos hμ hβ), le_div_iff₀ hβ, mul_comm]

theorem measurable_log_interval_term_1 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (log_interval_term e η h β j₁ j₂) := by
  unfold log_interval_term
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable fun μ : ℝ => ⌊Real.log (μ / β) / h⌋ :=
    Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h)
  exact (measurable_of_countable (log_window_weight e η h j₁ j₂)).comp h1

theorem ball_pair_weight_eq_indicator_sum (g : FiniteSetWithZeroAndFinset) (i₀ i₁ : ℕ) (μ : ℝ) :
    ((g.ball_pair_weight i₀ i₁ 0 μ : ℝ≥0) : ℝ) = ∑ i ∈ Finset.Ico i₀ i₁, (g.tendsto_centered_value_log i).indicator (fun _ => (1 : ℝ)) μ := by
  simp only [FiniteSetWithZeroAndFinset.ball_pair_weight, ite_true, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : μ ∈ g.tendsto_centered_value_log i <;> simp [Set.indicator, hi]

theorem measurable_ball_pair_weight (g : FiniteSetWithZeroAndFinset) (i₀ i₁ : ℕ) :
    Measurable fun μ => ((g.ball_pair_weight i₀ i₁ 0 μ : ℝ≥0) : ℝ) := by
  simp_rw [ball_pair_weight_eq_indicator_sum]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

end FiniteExponentialSum_1
end com_125
