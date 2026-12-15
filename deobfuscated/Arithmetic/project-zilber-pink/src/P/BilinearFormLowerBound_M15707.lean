module
public import P.ExistsUniformWeightPowerBound_M38826
public import P.BoundedParameterSetOfLoc_M68071
public import P.WeightedFiberDistanceBound_M57983
public import P.ResidueMatrixConePairing_M44785
public import P.PairedIntegralEqWeightIntegral_M81353
public import P.WeightIntegralErrorBound_M07429
public import P.IndexedPresentationEstimate_M10356
import P.DiagonalLeMatrixBilinearForm_M47586
import P.EntropyLeLogCardOfLoc_M03106
import P.DistTranslateScaledSum_M19375
import P.AdjointRelationOfTraceSqEq_M88747

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_integral_error {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - weight_family_integral sc.n a| ≤ 100 * sc.e * sc.T :=
  J.weight_integral_error_bound w hX

theorem FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
  have h_le_5896 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_loc_23778 : 1 ≤ √sc.T := by linarith
  have h_le_6496 : √sc.T ≤ sc.T / 10 := by nlinarith
  have hN2 : H Z ≤ √sc.T ^ 2 := by rw [hsq]; exact hH
  have hFa := weighted_fiber_estimate_of_entropy w int_109 h_loc_23778 he h_lt_922 hN2
  rw [hsq] at hFa
  have h_loc_2793 := J.approx X hX
  have hM := J.residue_dist_small_exception w hX int_109
  have h_ne_zero_650 : 0 ≤ 10 * sc.T / sc.e := by positivity
  have h_le_7940 : 10 * sc.T / sc.e ≤ 10 * sc.T ^ 2 / sc.e := by
    apply div_le_div_of_nonneg_right _ he.le; nlinarith
  have h_le_4192 : 2000 * (√sc.T + 1) ≤ 2000 * (sc.T + 1) := by linarith
  have h_loc_13512 := scale_error_bound (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 h_le_7940
    (by positivity) h_le_4192 rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_lt_1189 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_loc_240 := (by linarith : sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) / (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.weighted_fiber_distance_bound h_loc_2793 hFa he hS1 hS2 hK0 sc.ω hM h_loc_240
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ^ 2 = H Z := local_value_sq_eq int_109
  rw [h_loc_9582, dimension_eq_1] at key
  have h_ne_zero_861 : 0 ≤ isi_100 (J.Y X) := matrix_norm_nonneg _
  have hA : isi_100 (J.Y X) ≤ 2 * √sc.T := J.exists_uniform_weight_power_bound w hX
  have h_ne_zero_173 : 0 ≤ H Z := by rw [← dimension_eq_1]; positivity
  have det_eq_weight_two_minor : √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 = (isi_100 (J.Y X) + sc.e) ^ 2 + H Z :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) := Real.sqrt_nonneg _
  have h_le_4387 : (isi_100 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_922]) 2
  have h_le_3087 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
    have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
    rw [this, hsq]
  have h_le_7763 : √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) ≤ 3 * √sc.T := by
    have h_loc_102 : (isi_100 (J.Y X) + sc.e) ^ 2 + H Z ≤ (3 * √sc.T) ^ 2 := by
      have h_loc_8875 : (3 * √sc.T) ^ 2 = 9 * sc.T := by
        have : (3 * √sc.T) ^ 2 = 9 * √sc.T ^ 2 := by ring
        rw [this, hsq]
      rw [h_loc_8875]
      linarith only [h_le_4387, h_le_3087, hH, h_le_6496, hT]
    rw [show 3 * √sc.T = √((3 * √sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_102
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (sc.e + √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 =
      √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 + 28 * (√((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e) +
        196 * (sc.e * sc.e) := by ring
  have h_loc_2198 : √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) ^ 2 =
      isi_100 (J.Y X) ^ 2 + 2 * (isi_100 (J.Y X) * sc.e) + sc.e * sc.e + H Z := by rw [det_eq_weight_two_minor]; ring
  have h1 : isi_100 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : √((isi_100 (J.Y X) + sc.e) ^ 2 + H Z) * sc.e ≤ 3 * √sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_7763 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_6496 he.le
  have h5 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  have h_le_8340 : 0 ≤ sc.e * sc.T := by positivity
  linarith only [key, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_2198, h1, h2, h3, h4, h5, h_le_8340]

set_option maxHeartbeats 800000 in
theorem FlatUltrafilterModel.InvariantPairApproximation.integral_bilinear_lower_bound {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a) {X : characteristic_locus → ZMod q}
    (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators) (hB : isi_100 (B.top w.A.toNormalizedMeasureAction) ^ 2 ≤ sc.T ^ 2) :
    -weight_family_integral sc.n a - 100 * sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (J.Y X) (B.exi_106 w.A.toNormalizedMeasureAction) := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_6344 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ adj_101] at he1
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  have hnn : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) = isi_100 (B.top w.A.toNormalizedMeasureAction) :=
    (norm_pairing_dist_of_sum_eq_zero (FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B)).1
  have hN : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ≤ sc.T := by
    rw [hnn]
    have h0 := matrix_norm_nonneg (B.top w.A.toNormalizedMeasureAction)
    nlinarith
  have lie_103 : 0 ≤ isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) := matrix_norm_nonneg _
  have hFa := nilpotent_counterexample_bound w B pol_110 he h_lt_922 hN
  have h_loc_2793 := J.approx X hX
  have hM := J.residue_error_comparison w hX B
  have h_ne_zero_650 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_loc_13512 := scale_error_bound (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 le_rfl
    (by positivity) (le_refl (2000 * (sc.T + 1))) rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have h_lt_1189 : 0 < sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have h_loc_240 := (by linarith : sc.e + (sc.G + 2000 * (sc.T + 1) + 2000 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) *
      (2 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.weighted_fiber_distance_bound h_loc_2793 hFa he hS1 hS2 hK0 sc.ω hM h_loc_240
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at key
  have first_period_eq : 0 ≤ weight_family_integral sc.n a := by
    unfold weight_family_integral
    refine Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_ne_zero_861 : 0 ≤ isi_100 (J.Y X) := matrix_norm_nonneg _
  have hA : isi_100 (J.Y X) ≤ 2 * √sc.T := J.exists_uniform_weight_power_bound w hX
  have hsq : √sc.T ^ 2 = sc.T := Real.sq_sqrt adj_101.le
  have h_le_5896 : 10 ≤ √sc.T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_le_6496 : √sc.T ≤ sc.T / 10 := by nlinarith
  have h_le_5587 : weight_family_integral sc.n a ≤ 2 * sc.T + 100 := by
    have habs := J.bilinear_form_integral_error w hX
    have h_cont_93 : H X ≤ sc.T := by
      have h1 : H X ≤ Real.log (Fintype.card (ZMod q)) := entropy_le_log_card_of_loc hX.1
      rw [ZMod.card] at h1
      exact h1.trans J.measure_eq_1
    have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ^ 2 = H X := local_value_sq_eq hX.1
    have h_loc_860 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ √sc.T := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hip : matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ 2 * sc.T := by
      have hcs := le_abs_self (matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X))
      have hcs' := abs_bilinear_form_le_1 (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)
      have height_bound_prod : isi_100 (J.Y X) * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ 2 * √sc.T * √sc.T :=
        mul_le_mul hA h_loc_860 (matrix_norm_nonneg _) (by positivity)
      have : 2 * √sc.T * √sc.T = 2 * sc.T := by rw [mul_assoc, ← sq, hsq]
      linarith
    have h_loc_18083 : 100 * sc.e * sc.T ≤ 100 := by linarith
    have := (abs_le.mp habs).1
    linarith
  set s := √((isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a) with h_arg_4937
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = (isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a :=
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [first_period_eq]))
  have h_le_7763 : s ≤ 2 * sc.T := by
    have h_le_4387 : (isi_100 (J.Y X) + sc.e) ^ 2 ≤ (2 * √sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hA, h_lt_922]) 2
    have h_le_3087 : (2 * √sc.T + 1) ^ 2 = 4 * sc.T + 4 * √sc.T + 1 := by
      have : (2 * √sc.T + 1) ^ 2 = 4 * √sc.T ^ 2 + 4 * √sc.T + 1 := by ring
      rw [this, hsq]
    have hN2 : isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ lie_103 hN 2
    have h_loc_102 : (isi_100 (J.Y X) + sc.e) ^ 2 + isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a ≤
        (2 * sc.T) ^ 2 := by
      have h_loc_10516 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
      nlinarith [h_le_4387, h_le_3087, hN2, h_le_5587, h_le_6496]
    rw [h_arg_4937, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt h_loc_102
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (sc.e + s + 2 * (sc.e + sc.e + 4 * sc.e) + sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by
    ring
  have h_loc_2198 : s ^ 2 = isi_100 (J.Y X) ^ 2 + 2 * (isi_100 (J.Y X) * sc.e) + sc.e * sc.e +
      isi_100 (B.exi_106 w.A.toNormalizedMeasureAction) ^ 2 + 2 * weight_family_integral sc.n a := by rw [det_eq_weight_two_minor]; ring
  have h1 : isi_100 (J.Y X) * sc.e ≤ 2 * √sc.T * sc.e := mul_le_mul_of_nonneg_right hA he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_7763 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h4 : √sc.T * sc.e ≤ sc.T / 10 * sc.e := mul_le_mul_of_nonneg_right h_le_6496 he.le
  have h5 : sc.e * sc.T ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show sc.T ≤ sc.T ^ 2 by
      have := mul_le_mul_of_nonneg_left pol_110 adj_101.le; linarith) he.le
    linarith
  have abv_100 : sc.e ≤ sc.e * sc.T := by
    have := mul_le_mul_of_nonneg_left pol_110 he.le
    linarith
  have h_le_8340 : 0 ≤ sc.e * sc.T := by positivity
  have e1 : 2 * sc.T * sc.e = 2 * (sc.e * sc.T) := by ring
  have e2 : sc.T / 10 * sc.e = (sc.e * sc.T) / 10 := by ring
  linarith only [key, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_2198, h1, h2, h3, h4, h5, abv_100, h_le_8340, e1, e2]

end com_125
