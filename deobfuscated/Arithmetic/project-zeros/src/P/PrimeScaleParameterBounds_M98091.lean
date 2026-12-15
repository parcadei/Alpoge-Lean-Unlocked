module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace com_125

theorem prime_scale_parameter_bounds {S L l P k : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_loc_3728 : L ^ 40 ≤ S) (hl : S ^ 60 ≤ l)
    (h_loc_11775 : l ^ 2 ≤ P) (h_le_110 : Real.log P ≤ L) (prime_measure_eq_4 : 3 ≤ k) (h_le_3510 : k ≤ L ^ 2) :
    k ≤ P ∧ 2 * l < P ∧ 4 * k * l * √(Real.log P) / P ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have coefficient_norm_4 : (1 : ℝ) ≤ L := by linarith
  have h_le_7420 : L ^ 2 ≤ S := le_trans (pow_le_pow_right₀ coefficient_norm_4 (by norm_num)) h_loc_3728
  have h_le_542 : L ^ 3 ≤ S := le_trans (pow_le_pow_right₀ coefficient_norm_4 (by norm_num)) h_loc_3728
  have h_le_6323 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  have h_le_3287 : S ≤ S ^ 58 := le_self_pow₀ hS1 (by norm_num)
  have h_le_2887 : 4 * S ^ 2 ≤ S ^ 60 := by
    have h : S ^ 60 = S ^ 58 * S ^ 2 := by ring
    rw [h]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ S) 2]
  have h_loc_7240 : 4 * S ^ 2 ≤ l := le_trans h_le_2887 hl
  have h_le_8448 : 100 ≤ l := by nlinarith
  have hlo_200 : 0 < l := by linarith
  have hll : l ≤ l ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hP0 : 0 < P := by linarith
  have hle_124 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hsq : √(Real.log P) ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have exists_compatible_local_transform : 4 * k * √(Real.log P) ≤ l := by
    have h : k * √(Real.log P) ≤ L ^ 2 * L :=
      mul_le_mul h_le_3510 hsq (Real.sqrt_nonneg _) (by positivity)
    have h3 : L ^ 2 * L = L ^ 3 := by ring
    nlinarith
  refine ⟨by linarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [div_le_one hP0]
    calc 4 * k * l * √(Real.log P) = l * (4 * k * √(Real.log P)) := by ring
      _ ≤ l * l := mul_le_mul_of_nonneg_left exists_compatible_local_transform hlo_200.le
      _ = l ^ 2 := by ring
      _ ≤ P := h_loc_11775
  · rw [inv_eq_one_div, div_le_div_iff₀ hlo_200 (by positivity)]
    linarith
  · have h2 : 10000 ≤ S ^ 2 := by nlinarith
    have abv_100 : S ^ 2 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
    have h7 : S ^ 7 = S ^ 6 * S := by ring
    rw [h7]
    nlinarith

end com_125
