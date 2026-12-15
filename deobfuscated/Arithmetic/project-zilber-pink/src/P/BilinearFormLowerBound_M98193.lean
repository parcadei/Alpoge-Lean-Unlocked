module
public import P.InvariantPairApproximation_M30483
public import P.CardCoordinateExtension_M32419
public import P.ExistsUniformWeightPowerBound_M89921
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.WeightedFiberDistanceBound_M72929
public import P.ResidueMatrixConePairing_M47491
public import P.PrimePairApproximation_M46623
public import P.WeightIntegralErrorBound_M42938
public import P.DiagonalLeMatrixBilinearForm_M12545
public import P.QuadraticScaleEstimate_M38156
public import P.UniformizationGeneratorBound_M90328
public import P.BilinearFormLowerBound_M15707

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field Ari_102.PrimeLocalAnalysis.FiniteMeasureModels Ari_102.PrimeLocalAnalysis.ResidueSums

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_integral_error {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (hc : w.extension_set_of_finset ≤ sc.T) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) :
    |matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.W X) - weight_family_integral sc.n a| ≤ 100 * sc.e * sc.T := by
  exact J.weight_integral_error_bound w hc hX

theorem FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (hc : w.extension_set_of_finset ≤ sc.T) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hH : H Z ≤ sc.T) :
    -(100 * sc.e * sc.T) ≤ matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.W Z) := by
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
  have h_loc_6340 : w.extension_set_of_finset ≤ sc.T := hc
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_domain_le_bound h_loc_6340
  have h_loc_7426 : √sc.T ≤ sc.T := by nlinarith
  have h_loc_13512 := RealEmbeddings.quadratic_scale_estimate_1 (S := sc.G + 10 * sc.T / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 h_le_7940
    (Real.sqrt_nonneg _) h_loc_7426 (by linarith [w.basis_card_pos.le, w.card_domain_le_bound]) h_loc_6340 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have h_lt_1189 : 0 < sc.G + 10 * sc.T / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) := by positivity
  have h_loc_240 := (by linarith : sc.e + (Fintype.card w.D : ℝ) * (sc.G + w.extension_set_of_finset * (√sc.T + 1) +
      w.extension_set_of_finset * (sc.G + 10 * sc.T / sc.e + 2) * (2 * (sc.G + 10 * sc.T / sc.e + 2) / sc.e)) /
        (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)) * sc.ω.Λ) < 1)
  have key := w.weighted_fiber_distance_bound h_loc_2793 hFa he hS1 hS2 hK0 sc.ω J.generated_algebra_of_ideal_bounds hM h_loc_240
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2)))) = sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T / sc.e + 2) ≠ 0 := by positivity
    rw [show 8 * (sc.G + 10 * sc.T / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T / sc.e + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 = H Z := local_value_sq_eq int_109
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

theorem FlatUltrafilterModel.InvariantPairApproximation.integral_bilinear_lower_bound {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (hc : w.extension_set_of_finset ≤ sc.T) {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators)
    (hB : isi_100 (B.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -weight_family_integral sc.n a - 100 * sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (J.Y X) (B.exi_106 w.W) := by
  exact RealEmbeddings.uniformization_generator_bound w J hc hX B hB

end com_125.Field.Quantitative_1
