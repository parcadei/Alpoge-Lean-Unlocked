module

public import P.ExistsResidueSpecialization_M80458
public import P.FiltrationLevelConditionBoundedFiltrat_M52114
public import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace ExtendedRiemannHypothesis_1.ArithmeticMeasure_4
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounded_product_ring_of_height (w : Quantitative_1.FlatUltrafilterModel L) {Γ : Type} {Y : characteristic_locus → Γ} (hY : Loc Y) {T : ℝ} (hT : 10 ^ 8 ≤ T)
    (hH : Ari_102.PrimeLocalAnalysis.H Y ≤ T ^ (1 / 4 : ℝ)) : BoundedProductRing w.toExt (Real.sqrt T) (T ^ 3)⁻¹ (witt_lift_matrix_condition w.W Y) := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  let a : ℝ≥0 := ⟨Real.sqrt T, Real.sqrt_nonneg T⟩
  have ha0 : 0 < a := by
    change (0 : ℝ) < Real.sqrt T
    exact Real.sqrt_pos.mpr adj_101
  have h_loc_10277 : (a : ℝ) ^ 2 = T := Real.sq_sqrt adj_101.le
  refine ⟨(witt_lift_matrix_condition w.W Y).prime_weight_bound_of_uniform_estimate a, filtration_level_of_weight_bound a _, ?_⟩
  have hd := filtration_integrability_condition.dist_sq_approx_le_pow (integrable_of_local_condition (W := w.W) hY) (le_refl (isi_100 (witt_lift_matrix_condition w.W Y))) ha0 (k := 20) (by norm_num)
  have hn : isi_100 (witt_lift_matrix_condition w.W Y) ^ 2 = Ari_102.PrimeLocalAnalysis.H Y := local_value_sq_eq hY
  rw [h_loc_10277, hn] at hd
  set u := T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_lt_332 : u ^ 4 = T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have h_le_7587 : (100 : ℝ) ≤ u := by
    have h4 : (100 : ℝ) ^ 4 ≤ u ^ 4 := by rw [h_lt_332]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) hu0.le (by norm_num)).mp h4
  set v := u⁻¹ with wed_100
  have height_cons_one_le_sum : 0 < v := inv_pos.mpr hu0
  have huv : u * v = 1 := mul_inv_cancel₀ hu0.ne'
  have h_le_6480 : v ≤ 1 / 100 := by
    rw [wed_100, one_div]
    exact inv_anti₀ (by norm_num) h_le_7587
  have h_ne_zero_173 : 0 ≤ Ari_102.PrimeLocalAnalysis.H Y := by rw [← hn]; positivity
  set q := 2 * ((20 : ℕ) : ℝ) * Ari_102.PrimeLocalAnalysis.H Y / T with hq
  have tan_101 : 0 ≤ q := by rw [hq]; positivity
  have hqv : q ≤ 40 * v ^ 3 := by
    rw [hq, ← h_lt_332, div_le_iff₀ (by positivity)]
    have : 40 * v ^ 3 * u ^ 4 = 40 * u * (u * v) ^ 3 := by ring
    rw [this, huv]
    push_cast
    nlinarith
  have h_ne_zero_132 : q ^ 20 ≤ (40 * v ^ 3) ^ 20 := pow_le_pow_left₀ tan_101 hqv 20
  have hsq : dist (witt_lift_matrix_condition w.W Y) ((witt_lift_matrix_condition w.W Y).prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ ((T ^ 3)⁻¹) ^ 2 := by
    have h_lt_1271 : (T ^ 3)⁻¹ = v ^ 12 := by
      rw [← h_lt_332, wed_100]
      ring
    have h_loc_3471 : T * q ^ 20 ≤ v ^ 24 := by
      calc T * q ^ 20 ≤ u ^ 4 * (40 * v ^ 3) ^ 20 := by
              rw [← h_lt_332]; exact mul_le_mul_of_nonneg_left h_ne_zero_132 (by positivity)
        _ = (u * v) ^ 4 * (40 ^ 20 * v ^ 32) * v ^ 24 := by ring
        _ ≤ 1 * 1 * v ^ 24 := by
              rw [huv, one_pow]
              gcongr
              calc (40 : ℝ) ^ 20 * v ^ 32 ≤ 40 ^ 20 * (1 / 100) ^ 32 := by gcongr
                _ ≤ 1 := by norm_num
        _ = v ^ 24 := by ring
    rw [h_lt_1271]
    calc dist (witt_lift_matrix_condition w.W Y) ((witt_lift_matrix_condition w.W Y).prime_weight_bound_of_uniform_estimate a) ^ 2 ≤ T * q ^ 20 := hd
      _ ≤ v ^ 24 := h_loc_3471
      _ = (v ^ 12) ^ 2 := by ring
  have hpos : 0 ≤ (T ^ 3)⁻¹ := by positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hpos (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

end ExtendedRiemannHypothesis_1.ArithmeticMeasure_4

end
