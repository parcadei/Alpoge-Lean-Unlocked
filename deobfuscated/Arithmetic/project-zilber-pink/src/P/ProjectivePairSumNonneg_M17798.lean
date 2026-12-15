module
public import P.AggregateProfileBound_M90746
import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.FixedPairDecomposition
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem subspace_comparison_le_uniform_error_1 {a a' : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (ha' : nonnegative_function_family_bound n a') {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ ima_100 p, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    subspace_comparison p n a a' ≤ n * (δ ^ 2 * (rea_101 p).real Set.univ) := by
  have hm : ∀ m ∈ Finset.range n, summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a' m)) ≤ δ ^ 2 * (rea_101 p).real Set.univ := by
    intro m _
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (((com_125.mat_100 p (a m) μ : ℝ≥0) : ℝ) - (com_125.mat_100 p (a' m) μ : ℝ≥0)) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ ima_100 p
      · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h m μ hμ) 2
      · simp only [com_125.mat_100, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero]
        nlinarith [sq_nonneg δ]
    calc summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a' m))
        ≤ ∫ _μ, δ ^ 2 ∂rea_101 p := by
          unfold summable_on_cone_of_polynomial_bound
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
      _ = δ ^ 2 * (rea_101 p).real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc subspace_comparison p n a a' ≤ ∑ _m ∈ Finset.range n, δ ^ 2 * (rea_101 p).real Set.univ := Finset.sum_le_sum hm
    _ = n * (δ ^ 2 * (rea_101 p).real Set.univ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem projective_pair_sum_nonneg (N : Finset (OnePoint (ZMod p))) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) :
    0 ≤ projective_pair_sum p n N a c := by
  unfold projective_pair_sum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ => ?_)
  refine setIntegral_nonneg (by unfold ima_100; exact measurableSet_Ioo) fun μ hμ => ?_
  have h := projective_family_weight_le (N := N) (a - c) m hμ
  have h0 : (0 : ℝ) ≤ projective_family_weight N (a - c) m μ := NNReal.coe_nonneg _
  have h1 : (projective_family_weight N (a - c) m μ : ℝ) ≤ fin_112 N (a - c) m μ := by exact_mod_cast h
  nlinarith

end com_125.Cone.FixedPairDecomposition
