module

public import P.ConfigurationMapNormalization_M98452
public import P.DifferentBoundLeScale_M56510
public import P.GaloisWeightLeSqDivFour_M31588
public import P.ResidueDistSmallException_M58282
public import P.DistLeOfNearNonnegPairing_M55761
public import P.ResidueErrorComparison_M97700
public import P.WeightedFiberEstimateOfEntropy_M11483
public import P.WeightedFiberDistanceBound_M72929
public import P.QuadraticScaleEstimate_M38156

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily

theorem linear_error_growth_bound {T G e Λ d c : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (he : 0 < e) (he1 : e ≤ 1 / T)
    (hΛ : (G / e) ^ 20 ≤ Λ) (hc0 : 0 ≤ c) (hc : c ≤ T) (has_matrix_derivative_at_ratio : 0 ≤ d) (hd : d ≤ T) :
    1 / 5 + d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) < 1 := by
  have adj_101 : 0 < T := by linarith
  have hG : 100 ≤ G := by linarith
  have hne_106 : 0 < G := by linarith
  have h_lt_922 : e ≤ 1 := le_trans he1 (by rw [div_le_one adj_101]; linarith)
  have hS : G + 2 ≤ 2 * G := by linarith
  have h_le_3399 : d ≤ G := hd.trans hle_120
  have combine_polynomial_atlases : c ≤ G := hc.trans hle_120
  have h_loc_20711 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ 10 * G ^ 4 / e := by
    have hA : 0 ≤ 2 * (G + 2) / e := div_nonneg (by linarith) he.le
    have hB : 2 * (G + 2) / e ≤ 4 * G / e := div_le_div_of_nonneg_right (by linarith) he.le
    have hC : c * (G + 2) ≤ G * (2 * G) := mul_le_mul combine_polynomial_atlases hS (by linarith) hne_106.le
    have hD : c * (G + 2) * (2 * (G + 2) / e) ≤ G * (2 * G) * (4 * G / e) :=
      mul_le_mul hC hB hA (mul_nonneg hne_106.le (by linarith))
    have hE : 0 ≤ G + G + c * (G + 2) * (2 * (G + 2) / e) :=
      add_nonneg (by linarith) (mul_nonneg (mul_nonneg hc0 (by linarith)) hA)
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 4 / e := by
      rw [le_div_iff₀ he]
      have h1 : G ^ 2 * e ≤ G ^ 2 * 1 := mul_le_mul_of_nonneg_left h_lt_922 (sq_nonneg G)
      have h3 : G ^ 2 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    calc d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) ≤ G * (G + G + G * (2 * G) * (4 * G / e)) :=
          mul_le_mul h_le_3399 (by linarith) hE hne_106.le
      _ = 2 * G ^ 2 + 8 * (G ^ 4 / e) := by ring
      _ ≤ 2 * G ^ 4 / e + 8 * (G ^ 4 / e) := by linarith
      _ = 10 * G ^ 4 / e := by ring
  have ten_101 : e ^ 2 / (16 * G) * (G / e) ^ 20 = G ^ 19 / (16 * e ^ 18) := by
    have he0 : e ≠ 0 := he.ne'
    have h_loc_20583 : G ≠ 0 := hne_106.ne'
    field_simp
  have hK1 : e ^ 2 / (16 * G) ≤ e ^ 2 / (8 * (G + 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)
  have h_loc_2886 : G ^ 19 / (16 * e ^ 18) ≤ e ^ 2 / (8 * (G + 2)) * Λ := by
    calc G ^ 19 / (16 * e ^ 18) = e ^ 2 / (16 * G) * (G / e) ^ 20 := ten_101.symm
      _ ≤ e ^ 2 / (8 * (G + 2)) * (G / e) ^ 20 := mul_le_mul_of_nonneg_right hK1 (by positivity)
      _ ≤ e ^ 2 / (8 * (G + 2)) * Λ := mul_le_mul_of_nonneg_left hΛ (div_nonneg (sq_nonneg e) (by linarith))
  have key : 2 * (10 * G ^ 4 / e) ≤ G ^ 19 / (16 * e ^ 18) := by
    have hq : 2 * (10 * G ^ 4 / e) = 20 * G ^ 4 / e := by ring
    rw [hq, div_le_div_iff₀ he (mul_pos (by norm_num) (pow_pos he 18))]
    have h1 : e ^ 17 ≤ 1 := pow_le_one₀ he.le h_lt_922
    have h2 : (320 : ℝ) ≤ G ^ 15 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 15)
    have h3 : 320 * e ^ 17 ≤ G ^ 15 := by nlinarith [pow_nonneg he.le 17]
    calc 20 * G ^ 4 * (16 * e ^ 18) = (320 * e ^ 17) * (G ^ 4 * e) := by ring
      _ ≤ G ^ 15 * (G ^ 4 * e) := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hne_106.le 4) he.le)
      _ = G ^ 19 * e := by ring
  have hlt_101 : 0 < e ^ 2 / (8 * (G + 2)) * Λ :=
    lt_of_lt_of_le (div_pos (pow_pos hne_106 19) (mul_pos (by norm_num) (pow_pos he 18))) h_loc_2886
  have h_loc_19293 : d * (G + G + c * (G + 2) * (2 * (G + 2) / e)) / (e ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlt_101]
    linarith
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : com_125.Field.Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ}
  (R : EquivariantArithmeticFamily w sc c B)

theorem galois_pair_comparison {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a)
    (ha' : SublatticeShiftAndTailConditions w sc c B m' a') (hq : SmallRangeSequence w sc m q) (hq' : SmallRangeSequence w sc m' q') {X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {X' : characteristic_locus → mem_of_coordinate_extension w.D q'} (hX : siegel_uniformization_1 X) (hX' : siegel_uniformization_1 X') :
    -(sc.e * sc.T ^ 2) ≤ matrix_family_bilinear_form (R.pow_100 a q X) (R.pow_100 a' q' X') := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  obtain ⟨h_loc_6340, hIn, -⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_domain_le_bound h_loc_6340
  have hxa := R.approx X ha hq hX
  have h_loc_8140 := R.approx X' ha' hq' hX'
  have hM := LocalEquivariantData.coordinate_extension_estimate R hc ha ha' hq hq' hX hX'
  have h_loc_13512 := linear_error_growth_bound hT hle_120 he he1 sc.bound_trans_eq (by linarith [w.basis_card_pos.le, w.card_domain_le_bound]) h_loc_6340
    (by positivity) hd
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.weighted_fiber_distance_bound hxa h_loc_8140 he hS1 hS1 hK0 sc.ω hIn hM h_loc_13512
  have h_loc_9582 : √(8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2)))) = sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 2) * (sc.e ^ 2 / (8 * (sc.G + 2))) = sc.e ^ 2 by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at key
  have hx0 : 0 ≤ isi_100 (R.pow_100 a q X) := matrix_norm_nonneg _
  have h_loc_24277 : 0 ≤ isi_100 (R.pow_100 a' q' X') := matrix_norm_nonneg _
  have h_loc_6446 : isi_100 (R.pow_100 a q X) ≤ sc.T := DeterminantSemiInvariant.different_bound_le_scale R hc ha hq hX
  have h_le_8661 : isi_100 (R.pow_100 a' q' X') ≤ sc.T := DeterminantSemiInvariant.different_bound_le_scale R hc ha' hq' hX'
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + (isi_100 (R.pow_100 a' q' X') + sc.e) ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have rea_104 : r ^ 2 = (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + (isi_100 (R.pow_100 a' q' X') + sc.e) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h_mem_771 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (isi_100 (R.pow_100 a' q' X') + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (2 * sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e / sc.T ^ 2 + 4 * sc.e) + sc.e) ^ 2 ≤
      (r + 15 * sc.e) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (r + 15 * sc.e) ^ 2 = r ^ 2 + 30 * (r * sc.e) + 225 * (sc.e * sc.e) := by ring
  have h_loc_5090 : r ^ 2 = isi_100 (R.pow_100 a q X) ^ 2 + 2 * (isi_100 (R.pow_100 a q X) * sc.e) + isi_100 (R.pow_100 a' q' X') ^ 2 +
      2 * (isi_100 (R.pow_100 a' q' X') * sc.e) + 2 * (sc.e * sc.e) := by rw [rea_104]; ring
  have h1 : isi_100 (R.pow_100 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_6446 he.le
  have h_loc_21736 : isi_100 (R.pow_100 a' q' X') * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_le_8661 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_mem_771 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ sc.T by linarith) he.le
    linarith
  linarith only [key, hD, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_5090, h1, h_loc_21736, h2, h3, h4, h5, he]

theorem bilinear_form_lower_bound_1 {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) {Δ : Type} [Fintype Δ] {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ matrix_family_bilinear_form (R.pow_100 a q X) (witt_lift_matrix_condition w.W Z) := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  obtain ⟨h_loc_6340, hIn, -⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_domain_le_bound h_loc_6340
  have hxa := R.approx X ha hq hX
  have hFa := com_125.Field.Quantitative_1.weighted_fiber_estimate_of_entropy w int_109 pol_110 he h_lt_922 hH
  have hM := LocalMeasure_2.residue_dist_small_exception R hc ha hq hX int_109
  have h_ne_zero_650 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_loc_13512 := com_125.Field.Quantitative_1.RealEmbeddings.quadratic_scale_estimate_1 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 le_rfl
    adj_101.le le_rfl (by linarith [w.basis_card_pos.le, w.card_domain_le_bound]) h_loc_6340 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.weighted_fiber_distance_bound hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_loc_13512
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  have dimension_eq_1 : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 = H Z := local_value_sq_eq int_109
  rw [h_loc_9582, dimension_eq_1] at key
  have h_ne_zero_173 : 0 ≤ H Z := by rw [← dimension_eq_1]; positivity
  have hx0 : 0 ≤ isi_100 (R.pow_100 a q X) := matrix_norm_nonneg _
  have h_loc_6446 : isi_100 (R.pow_100 a q X) ≤ sc.T := DeterminantSemiInvariant.different_bound_le_scale R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set r := √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + H Z) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have rea_104 : r ^ 2 = (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + H Z := Real.sq_sqrt (by positivity)
  have h_mem_771 : r ≤ 2 * sc.T := by
    rw [hr, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have hD : (sc.e + r + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (r + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (r + 14 * sc.e) ^ 2 = r ^ 2 + 28 * (r * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_loc_5090 : r ^ 2 = isi_100 (R.pow_100 a q X) ^ 2 + 2 * (isi_100 (R.pow_100 a q X) * sc.e) + sc.e * sc.e + H Z := by
    rw [rea_104]; ring
  have h1 : isi_100 (R.pow_100 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_6446 he.le
  have h2 : r * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_mem_771 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right pol_110 he.le
    linarith
  linarith only [key, hD, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_5090, h1, h2, h3, h4, h5, he]

theorem integral_bilinear_lower_bound {m q : ℕ} [NeZero q] {a : galois_weight_type L} (hc : 1 ≤ c) (ha : SublatticeShiftAndTailConditions w sc c B m a) (hq : SmallRangeSequence w sc m q)
    {X : characteristic_locus → mem_of_coordinate_extension w.D q} (hX : siegel_uniformization_1 X) (matrix_reindex_condition : FilteredNilpotentGenerators) (hB : isi_100 (matrix_reindex_condition.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -galois_weight_bound_2 m a - sc.e * sc.T ^ 2 ≤ matrix_family_bilinear_form (R.pow_100 a q X) (matrix_reindex_condition.exi_106 w.W) := by
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have he := sc.ramification_index_pos
  have he1 := sc.linear_count_le_log_cube
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_4378 : sc.e ≤ 1 / 100 := le_trans he1 (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
  have h_lt_922 : sc.e ≤ 1 := by linarith
  obtain ⟨h_loc_6340, hIn, -⟩ := ArithmeticVolume_6.configuration_map_normalization ha
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans w.card_domain_le_bound h_loc_6340
  have hnn : isi_100 (matrix_reindex_condition.exi_106 w.W) = isi_100 (matrix_reindex_condition.top w.W) := (norm_pairing_dist_of_sum_eq_zero (FilteredNilpotentGenerators.adj_100 (W := w.W) matrix_reindex_condition)).1
  have lie_103 : 0 ≤ isi_100 (matrix_reindex_condition.exi_106 w.W) := matrix_norm_nonneg _
  have hN : isi_100 (matrix_reindex_condition.exi_106 w.W) ≤ sc.T := by
    rw [hnn]
    have h0 := matrix_norm_nonneg (matrix_reindex_condition.top w.W)
    nlinarith
  have hxa := R.approx X ha hq hX
  have hFa := com_125.Field.Quantitative_1.nilpotent_counterexample_bound w matrix_reindex_condition pol_110 he h_lt_922 hN
  have hM := ArithmeticPrimeCones.residue_error_comparison R hc ha hq hX matrix_reindex_condition
  have h_ne_zero_650 : 0 ≤ 10 * sc.T ^ 2 / sc.e := by positivity
  have h_loc_13512 := com_125.Field.Quantitative_1.RealEmbeddings.quadratic_scale_estimate_1 (S := sc.G + 10 * sc.T ^ 2 / sc.e + 2)
    (K := sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) hT hle_120 he he1 sc.bound_trans_eq h_ne_zero_650 le_rfl
    adj_101.le le_rfl (by linarith [w.basis_card_pos.le, w.card_domain_le_bound]) h_loc_6340 (by positivity) hd rfl rfl
  have hS1 : sc.G + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hS2 : 10 * sc.T ^ 2 / sc.e + 2 * sc.e ≤ sc.G + 10 * sc.T ^ 2 / sc.e + 2 := by linarith
  have hK0 : 0 < sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)) := div_pos (pow_pos he 2) (by linarith)
  have key := w.weighted_fiber_distance_bound hxa hFa he hS1 hS2 hK0 sc.ω hIn hM h_loc_13512
  have h_loc_9582 : √(8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2)))) =
      sc.e := by
    have valuation_extension_6 : 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) ≠ 0 := by linarith
    rw [show 8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2) * (sc.e ^ 2 / (8 * (sc.G + 10 * sc.T ^ 2 / sc.e + 2))) =
      sc.e ^ 2 by rw [← mul_div_assoc, mul_div_cancel_left₀ _ valuation_extension_6]]
    exact Real.sqrt_sq he.le
  rw [h_loc_9582] at key
  have first_period_eq : 0 ≤ galois_weight_bound_2 m a := by
    unfold galois_weight_bound_2 weight_family_integral
    refine Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have h_loc_22759 : sc.ω.S.Nonempty := by
    obtain ⟨P, hP, -⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω hM (by norm_num)
    exact ⟨P, hP⟩
  have h_le_5587 : galois_weight_bound_2 m a ≤ sc.T ^ 2 / 4 := valuation_sum_bound_1.galois_weight_le_sq_div_four ha h_loc_22759
  have hx0 : 0 ≤ isi_100 (R.pow_100 a q X) := matrix_norm_nonneg _
  have h_loc_6446 : isi_100 (R.pow_100 a q X) ≤ sc.T := DeterminantSemiInvariant.different_bound_le_scale R hc ha hq hX
  have hu0 : 0 ≤ sc.e / sc.T ^ 2 := div_nonneg he.le (sq_nonneg _)
  have hu : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  set s := √((isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : s ^ 2 = (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 + isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a :=
    Real.sq_sqrt (by positivity)
  have h_loc_23778 : s ≤ 2 * sc.T := by
    rw [hs, show 2 * sc.T = √((2 * sc.T) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : (isi_100 (R.pow_100 a q X) + sc.e) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ lie_103 hN 2
    nlinarith
  have hD : (sc.e + s + 2 * (sc.e / sc.T ^ 2 + sc.e + 4 * sc.e) + sc.e) ^ 2 ≤ (s + 14 * sc.e) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (s + 14 * sc.e) ^ 2 = s ^ 2 + 28 * (s * sc.e) + 196 * (sc.e * sc.e) := by ring
  have h_loc_2198 : s ^ 2 = isi_100 (R.pow_100 a q X) ^ 2 + 2 * (isi_100 (R.pow_100 a q X) * sc.e) + sc.e * sc.e +
      isi_100 (matrix_reindex_condition.exi_106 w.W) ^ 2 + 2 * galois_weight_bound_2 m a := by rw [det_eq_weight_two_minor]; ring
  have h1 : isi_100 (R.pow_100 a q X) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_6446 he.le
  have h2 : s * sc.e ≤ 2 * sc.T * sc.e := mul_le_mul_of_nonneg_right h_loc_23778 he.le
  have h3 : sc.e * sc.e ≤ 1 / 100 * sc.e := mul_le_mul_of_nonneg_right h_le_4378 he.le
  have h4 : 100 * (sc.T * sc.e) ≤ sc.e * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 100 * sc.T ≤ sc.T ^ 2 by nlinarith) he.le
    linarith
  have h5 : sc.e ≤ sc.T * sc.e := by
    have := mul_le_mul_of_nonneg_right pol_110 he.le
    linarith
  linarith only [key, hD, parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_2198, h1, h2, h3, h4, h5, he]

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5
