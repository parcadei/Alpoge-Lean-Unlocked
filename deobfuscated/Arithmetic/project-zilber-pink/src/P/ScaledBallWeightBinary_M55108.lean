module
public import P.FiniteBallBoundMono_M25350
public import P.MeasurableLogIntervalTerm_M74114

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasure_4

theorem scaled_ball_weight_binary (g : FiniteSetWithZeroAndFinset) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    scaled_ball_weight g iA Q m μ = 0 ∨ scaled_ball_weight g iA Q m μ = 1 := by
  unfold scaled_ball_weight FiniteSetWithZeroAndFinset.ball_pair_weight
  split_ifs with hm
  · by_cases h : iA + 1 ≤ finite_ball_cutoff g iA Q
    · have key := com_125.FiniteExponentialSum_1.ball_sum_eq_interval_indicator g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (finite_ball_cutoff g iA Q), (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.tendsto_centered_value_log i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((finite_ball_cutoff g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end GlobalMeasure_4

end com_125.Field.Quantitative_1.subspace_bound_condition
