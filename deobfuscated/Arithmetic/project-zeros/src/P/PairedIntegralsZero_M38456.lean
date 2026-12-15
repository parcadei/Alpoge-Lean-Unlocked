module
public import P.PairingResidueWeights_M05742
public import P.SimultaneousValuationWitnessEq_M41928
public import P.SubmodulePreorder_M44948
public import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_9
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)

theorem prime_measure_family_nonnegative {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.coefficient_level_condition n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ ima_100 p) (l : Fin (r + 1)) : com_125.nonnegative_function_family_bound n (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.eq_zero_of_forall_lie_eq_zero c U l) := by
  have hg : ∀ μ, recursive_weight_bound U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold recursive_weight_bound
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (recursive_weight_bound U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.eq_zero_of_forall_lie_eq_zero, hc.2 l j hj]

theorem paired_integrals_zero (n : ℕ) : com_125.Cone.paired_integrals_eq_diagonal p n (fun _ _ => 0) = 0 := by
  simp [com_125.Cone.paired_integrals_eq_diagonal, com_125.mat_100, prime_profile_value]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_9
