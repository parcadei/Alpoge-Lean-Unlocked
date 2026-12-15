module
public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

theorem balanced_indices_estimate_le_one_1 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : bal_100 j I m μ ≤ 1 := by
  unfold bal_100
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator, hμ]
  · simp

theorem family_bound_component {j n : ℕ} (hjn : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : nonnegative_function_family_bound n (bal_100 j I) := by
  refine ⟨fun m => ?_, ⟨1, balanced_indices_estimate_le_one_1 j I⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold bal_100
    split_ifs
    · exact measurable_one.indicator hI
    · exact measurable_const
  · unfold bal_100
    split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; omega) | simp
  · simp only [bal_100, ite_eq_right_iff]
    intro h
    omega

theorem balanced_indices_zero (I : Set ℝ) : bal_100 0 I = 0 := by
  funext m
  simp [bal_100]

end com_125
