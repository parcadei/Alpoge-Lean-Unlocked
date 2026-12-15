module
public import P.DistLeOfRareResidueError_M33057
public import P.PrimeIdealExtensionStep_M75466
public import P.ProdScaledConjugatesEqMinpoly_M42902
public import P.WeightParityTransform_M27182
public import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field
namespace GaloisExtensions_3

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fin_three_cast_injective_1 (k : ℕ) : Function.Injective fun v : Fin k => ((PrimeLocalAnalysis.polynomial_point_condition.prime_ideal_extension_step k v : ℤ) : L) := by
  intro a b h
  simp only [PrimeLocalAnalysis.polynomial_point_condition.prime_ideal_extension_step, Int.cast_neg, Int.cast_natCast, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def integral_unimodular_lifts (w : FlatUltrafilterModel L) {k : ℕ} (hk : 1 ≤ k) (z : Fin k → w.W.M.F) (R : ℕ) (hf : ∀ v, w.type_a_weight_parity_condition (z v))
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) : w.IntegralUnimodularLifts k where
  toData_1 := PrimeLocalAnalysis.polynomial_point_condition.tra_117 (fin_three_cast_injective_1 k) z R hz
  exists_factorial_unit_threshold_of_std v := !![1, ((v : ℕ) : 𝓞 L); 0, 1]
  cast v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PrimeLocalAnalysis.polynomial_point_condition.tra_117, cast_int_matrix, toF]
  one v := by simp [Matrix.det_fin_two]
  fin := hf
  H := k
  one_le := hk
  bound v i j := by
    have wed_100 : ((v : ℕ) : ℝ) ≤ k := by exact_mod_cast v.2.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    fin_cases i <;> fin_cases j
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')
    · simpa using (show NumberField.house ((((v : ℕ) : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using wed_100)
    · simpa using (show NumberField.house (((0 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simp)
    · simpa using (show NumberField.house (((1 : ℤ) : L)) ≤ k by rw [NumberField.house_intCast]; simpa using hk')

theorem valuation_comparison_bounds (w : FlatUltrafilterModel L) {k : ℕ} (E : w.IntegralUnimodularLifts k) (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) :
    w.type_a_weight_parity_condition (E.exi_113 ((Q : L), 1)) ∧ weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((Q : L), 1)) E.arithmetic_compatibility_of_three_comparisons ∧
      (E.exi_113 ((Q : L), 1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
  have hoff : E.uniform_polynomial_criterion ((Q : L), 1) := ArithmeticMeasure_12.uniform_polynomial_criterion_nat w.toMaskedCoefficientBounds E hg hQ
  have hp0 : ((Q : L), (1 : L)) ≠ 0 := hoff.1
  refine ⟨AdelicHeight.weight_parity_transform w.toMaskedCoefficientBounds E hoff, ?_, ?_⟩
  · rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff]; exact weighted_atlas_transform.Data_1.integral_filtration_at_infty _ hp0
  · rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ hoff]; exact weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 _ hp0

theorem equal_height_lift_estimate (w : FlatUltrafilterModel L) {k : ℕ} (E : w.IntegralUnimodularLifts k) {R Q : ℕ} {z : w.W.M.F} {l B' : ℝ} (val_151 : 1 ≤ k)
    (h_loc_3705 : 1 ≤ Q) (h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R) (hH : E.H = k) (hDz : ∀ v, w.height_1 (E.z v) = w.height_1 z)
    (h_loc_5154 : w.height_1 z ≤ l * B') (h_le_288 : 0 ≤ l * B') (hc0 : 0 ≤ w.extension_set_of_finset) :
    w.unimodular_lift_bound_1 w.extension_set_of_finset E (Q + k) ≤ w.extension_set_of_finset / 1000 * (2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
      (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) := by
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast val_151
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_loc_3705
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h_le_7928 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg h_loc_23798
  have h_le_646 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  unfold MaskedCoefficientBounds.unimodular_lift_bound_1
  rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h_loc_4634, hH]
  have hK1 : (1 : ℝ) ≤ (k : ℝ) * R + 1 := by nlinarith
  have h_loc_4741 : (2 : ℝ) ≤ 2 * (k : ℝ) * ((k : ℝ) * R + 1) := by nlinarith
  have h_loc_5194 : Real.log 2 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := Real.log_le_log (by norm_num) h_loc_4741
  have hle_124 : 0 ≤ Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) := le_trans (Real.log_nonneg (by norm_num)) h_loc_5194
  have h_mem_811 : Real.log ((Q + k : ℕ) : ℝ) ≤ Real.log 2 + Real.log Q + Real.log k := by
    rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have h_mem_2094 : 0 ≤ Real.log ((Q + k : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
  have coefficient_linear_map_3 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    have h1 : ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤ ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) := by
      have : (k : ℝ) * R + 1 ≤ ((k : ℝ) * R + 1) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this h_mem_2094
    have h2 : ((k : ℝ) * R + 1) ^ 2 * Real.log ((Q + k : ℕ) : ℝ) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h_loc_22556 : (k : ℝ) * w.height_1 z ≤ k * (l * B') := mul_le_mul_of_nonneg_left h_loc_5154 (by positivity)
  have h_le_6641 : 0 ≤ (k : ℝ) * (l * B') := mul_nonneg (by positivity) h_le_288
  have h_mem_1528 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) := by
    positivity
  have combine_arithmetic_bounds : (k : ℝ) * w.height_1 z + ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) +
      ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ) ≤
      2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) := by
    have h3 : ((k : ℝ) * R + 1) ^ 2 * Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) ≤
        ((k : ℝ) * R + 1) ^ 2 * (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hK2 : 0 ≤ w.extension_set_of_finset * ((k : ℝ) * R + 1) ^ 2 := by positivity
  calc w.extension_set_of_finset * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * w.height_1 z + ((k : ℝ) * R + 1) ^ 2 *
        Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ((k : ℝ) * R + 1) * Real.log ((Q + k : ℕ) : ℝ))
      ≤ w.extension_set_of_finset * ((k : ℝ) * R + 1) ^ 2 * (2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
        (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k))) :=
        mul_le_mul_of_nonneg_left combine_arithmetic_bounds hK2
    _ = _ := by ring

end GaloisExtensions_3
end com_125.Field.Quantitative_1
