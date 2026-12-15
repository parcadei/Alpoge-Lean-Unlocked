module
public import P.FlatUltrafilterModel_M04735
public import P.ScaleProfileNonneg_M29798

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace com_125
open Ari_102

theorem prime_interval_difference_bound {p : ℕ} (h_loc_18809 : Ari_102.Pri_101.ima_100 p = Set.Ioo 1 (p : ℝ)) {η l : ℝ} (hη : 0 < η)
    (h_le_7212 : η ≤ 1 / 5) (hl : 2 ≤ l) (mul_map_div_of_fixed : 2 * l ≤ p) {h_arg_3832 : ℝ → ℝ≥0}
    (abv_100 : ∀ μ ∈ Set.Ico 1 (p : ℝ), h_arg_3832 μ - PrimeLocalAnalysis.exists_aeval_compatible_specialization η l = PrimeLocalAnalysis.exists_bounded_degree_map η l μ) (μ : ℝ) :
    mat_100 p h_arg_3832 μ / l.toNNReal - (2 - η / 2).toNNReal = (η * scale_profile_1 η (μ / l)).toNNReal := by
  have hlo_200 : 0 < l := by linarith
  by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
  · have hc : mat_100 p h_arg_3832 μ = h_arg_3832 μ := by
      unfold mat_100
      rw [h_loc_18809, Set.indicator_of_mem hμ]
    rw [hc]
    have h := abv_100 μ ⟨hμ.1.le, hμ.2⟩
    have hr := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [NNReal.coe_sub_def, PrimeLocalAnalysis.exists_aeval_compatible_specialization] at hr
    rw [scaled_profile_eq hη hlo_200 μ, Real.coe_toNNReal _ (mul_nonneg hlo_200.le (by linarith) : (0 : ℝ) ≤ l * (2 - η / 2))] at hr
    apply NNReal.eq
    rw [NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal _ hlo_200.le,
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 - η / 2),
      Real.coe_toNNReal _ (mul_nonneg hη.le (scale_profile_nonneg hη _))]
    have e : (h_arg_3832 μ : ℝ) / l - (2 - η / 2) = ((h_arg_3832 μ : ℝ) - l * (2 - η / 2)) / l := by
      field_simp
    have e2 : max (((h_arg_3832 μ : ℝ) - l * (2 - η / 2)) / l) 0 = max ((h_arg_3832 μ : ℝ) - l * (2 - η / 2)) 0 / l := by
      rw [← max_div_div_right hlo_200.le, zero_div]
    rw [e, e2, hr]
    field_simp
  · have hc : mat_100 p h_arg_3832 μ = 0 := by
      unfold mat_100
      rw [h_loc_18809, Set.indicator_of_notMem hμ]
    rw [hc, zero_div, zero_tsub]
    have ht : scale_profile_1 η (μ / l) = 0 := by
      apply scale_profile_zero_outside
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hμ
      rcases hμ with h | h
      · left
        rw [div_le_iff₀ hlo_200]
        nlinarith
      · right
        rw [le_div_iff₀ hlo_200]
        nlinarith
    rw [ht, mul_zero, Real.toNNReal_zero]

end com_125
