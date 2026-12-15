module
public import P.AuxiliarySizeBounds_M63914

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

theorem Tow_100.full_truncation_eq_profile {g : FiniteSetWithZeroAndFinset} {L : ℕ} (t : Tow_100 g L) : (t.trunc t.n).concatenate_intervals = t.measure_profile g.K := by
  funext m μ
  simp only [ValuativeRankOneBounds.concatenate_intervals, Tow_100.trunc, Tow_100.measure_profile, Tow_100.linear_functional_bound_of_thresholds, Tow_100.n, one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [min_eq_left (t.anti (Nat.zero_le i)), min_eq_left (t.anti (Nat.zero_le (i + L)))]
  by_cases h : m < t.exists_common_period_mod_ideal i - t.exists_common_period_mod_ideal (i + L) <;> simp [h]

end com_125
