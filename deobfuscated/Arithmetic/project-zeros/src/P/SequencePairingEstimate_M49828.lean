module
public import P.SumMulMapSubSum_M10488

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalPrimeData

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p}


set_option maxHeartbeats 800000 in
theorem sequence_pairing_estimate (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') +
      1000 * Q.AnalyticActionHypotheses ^ (1000 : ℝ) * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_227 : 0 < sc.T⁻¹ := inv_pos.mpr adj_101
  have h_le_7421 : sc.T⁻¹ ≤ 1 := by nlinarith [mul_inv_cancel₀ adj_101.ne']
  have h_loc_20097 : sc.T ^ (-8 : ℤ) ≤ sc.T⁻¹ := zpow_neg_le_inv pol_110 (by norm_num)
  have h_loc_5160 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg adj_101.le _
  have map_zeta_ratio := Q.one_le_action_parameter
  have h_diff : (0 : ℝ) < Q.AnalyticActionHypotheses := by linarith
  have h_le_1699 : 1 ≤ g.β := one_le_residue_beta Q.D
  have h_ne_zero_1056 : (0 : ℝ) < g.β := by linarith
  have h_loc_4571 : ∀ k : ℕ, k ≤ 1000 → Q.AnalyticActionHypotheses ^ k ≤ Q.AnalyticActionHypotheses ^ (1000 : ℝ) := fun k hk => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le map_zeta_ratio (by exact_mod_cast hk)
  have h_loc_15170 : (0 : ℝ) ≤ Q.AnalyticActionHypotheses ^ (1000 : ℝ) := Real.rpow_nonneg h_diff.le _
  have hZ2 : Q.AnalyticActionHypotheses ≤ Q.AnalyticActionHypotheses ^ 2 := by nlinarith
  have h_le_3042 : Q.AnalyticActionHypotheses ^ 2 ≤ Q.AnalyticActionHypotheses ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hZ2 h_diff.le]
  have h_le_3873 : Q.AnalyticActionHypotheses ^ 3 ≤ Q.AnalyticActionHypotheses ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h_le_3042 h_diff.le]
  obtain ⟨hy2, -, hu2⟩ := Q.exists_uniform_weight_power_bound
  have dimension_eq_1 := Q.residue_model_values_eq.1
  have hy0 := matrix_norm_nonneg (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))
  have hu0 := matrix_norm_nonneg (S.dist_le_of_rare_residue_error Q.u')
  have hF0 := matrix_norm_nonneg (S.ControlledFiberMap Q.D.integer_index_set.X)
  have h_loc_17408 : isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ Q.AnalyticActionHypotheses := le_of_sq_le_sq_nonneg hy0 h_diff.le (by linarith)
  have h_loc_21798 : isi_100 (S.dist_le_of_rare_residue_error Q.u') ≤ Q.AnalyticActionHypotheses := le_of_sq_le_sq_nonneg hu0 h_diff.le (by linarith)
  have h_loc_17884 : isi_100 (S.ControlledFiberMap Q.D.integer_index_set.X) ≤ Q.AnalyticActionHypotheses := le_of_sq_le_sq_nonneg hF0 h_diff.le (by linarith)
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.vanishes_at_base, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_ne_zero_1096, hpr, hx⟩ := Q.square_corner_bounds Q.D.c₀
  have h_loc_22405 := Q.D.integer_shift_estimate (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_ne_zero_1096 hpr _ hx
  have h_loc_13417 := Q.E.residue_square_estimate Q.u' Q.field_condition_at
  have hyT : (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.AnalyticActionHypotheses * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_loc_20097 h_loc_5160 (by linarith)
  have h_loc_1774 : (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) ≤ 2 * Q.AnalyticActionHypotheses * sc.T⁻¹ :=
    mul_le_mul (by linarith) h_loc_20097 h_loc_5160 (by linarith)
  have h_le_5885 := mul_le_mul_of_nonneg_left h_le_7421 (by linarith : (0 : ℝ) ≤ 2 * Q.AnalyticActionHypotheses)
  have h_le_116 : isi_100 Q.restricted_transcendental_parameter ≤ 2 * Q.AnalyticActionHypotheses := by
    rw [(Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error Q.u')).1]
    exact le_of_sq_le_sq_nonneg (matrix_norm_nonneg _) (by linarith) (by nlinarith)
  have h_le_6020 : isi_100 Q.residue_transcendental_parameter ≤ 2 * Q.AnalyticActionHypotheses := by
    rw [(Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error Q.u')).2.1]
    exact le_of_sq_le_sq_nonneg (matrix_norm_nonneg _) (by linarith) (by nlinarith)
  rcases le_or_gt 1 (Q.measure_parameter + sc.T⁻¹) with hδ | hδ
  · have hc1 := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization Q.restricted_transcendental_parameter Q.residue_transcendental_parameter OnePoint.infty
    have nor_101 := (abs_le.mp (abs_bilinear_form_le_1 (Q.restricted_transcendental_parameter.exi_113 OnePoint.infty) (Q.residue_transcendental_parameter.exi_113 OnePoint.infty))).2
    rw [weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1, weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1] at nor_101
    have hc3 := mul_le_mul h_le_116 h_le_6020 (matrix_norm_nonneg _) (by linarith)
    have hlo_110 := (abs_le.mp (abs_bilinear_form_le_1 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u'))).1
    have h_loc_9592 := mul_le_mul h_loc_17408 h_loc_21798 hu0 h_diff.le
    have h_loc_21023 : (1 : ℝ) ≤ (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hδ (by norm_num)
    have h_le_6282 := mul_le_mul_of_nonneg_left h_loc_21023 (mul_nonneg (by norm_num) h_loc_15170 : (0 : ℝ) ≤ 1000 * Q.AnalyticActionHypotheses ^ (1000 : ℝ))
    have h_le_1215 := h_loc_4571 2 (by norm_num)
    linarith
  obtain ⟨δ, h_loc_7233⟩ : ∃ d : ℝ, d = Q.measure_parameter + sc.T⁻¹ := ⟨_, rfl⟩
  rw [← h_loc_7233] at hδ ⊢
  have h_ne_zero_1249 := Q.parameter_nonneg_3
  have prime_bound_le : 0 < δ := by rw [h_loc_7233]; linarith
  have h_le_7163 : Q.measure_parameter ≤ δ := by rw [h_loc_7233]; linarith
  have h_loc_16901 : sc.T⁻¹ ≤ δ := by rw [h_loc_7233]; linarith
  obtain ⟨r, hrd⟩ : ∃ x : ℝ, x = √δ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have rea_104 : r ^ 2 = δ := by rw [hrd]; exact Real.sq_sqrt prime_bound_le.le
  have hr1 : r ≤ 1 := by nlinarith only [rea_104, hδ, hr0]
  have hδr : δ ≤ r := by nlinarith only [rea_104, hr1, hr0]
  have h_loc_3239 : r ≤ δ ^ ((1 : ℝ) / 8) := by
    rw [hrd, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge prime_bound_le hδ.le (by norm_num)
  have hlt_103 : 0 < g.η := g.inv_sq_pos
  obtain ⟨e, hed⟩ : ∃ x : ℝ, x = Real.exp (-g.η) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [hed]; exact Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [hed]; have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
  have h_loc_7203 : e * (1 + g.η) ≤ 1 := by
    rw [hed]
    calc Real.exp (-g.η) * (1 + g.η) ≤ Real.exp (-g.η) * Real.exp g.η :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp g.η]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_mem_30 : 1 ≤ g.η * Q.AnalyticActionHypotheses := by
    have h := mul_le_mul_of_nonneg_left Q.inv_eta_le hlt_103.le
    rwa [mul_inv_cancel₀ hlt_103.ne'] at h
  have h_loc_3173 : g.η ≤ 2 * (1 - e) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - e) (by linarith [Q.error_le_inv_two_pow] : (0 : ℝ) ≤ 1 - g.η)]
  have homogeneous_pred : 1 ≤ 2 * Q.AnalyticActionHypotheses * (1 - e) := by linarith [mul_le_mul_of_nonneg_left h_loc_3173 h_diff.le]
  have h_le_6593 : 0 < 1 - e := by nlinarith only [homogeneous_pred, h_diff]
  obtain ⟨Int_100, h_arg_12154⟩ : ∃ x : ℝ, x = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_le_5498 : 1 ≤ Int_100 := by rw [h_arg_12154]; exact one_le_pow₀ hP1
  have h_loc_10729 := Q.pow_le.2
  have h_loc_7424 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by positivity
  obtain ⟨M, h_loc_14898⟩ : ∃ x : ℝ, x = Int_100 * g.β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [h_loc_14898]; exact one_le_mul_of_one_le_of_one_le h_le_5498 h_le_1699
  have first_period_eq : 0 ≤ M := by linarith
  have h_loc_9533 : g.β ≤ M := by rw [h_loc_14898]; exact le_mul_of_one_le_left h_ne_zero_1056.le h_le_5498
  have h_loc_9653 : measure_data_constant Q = (1 - e) * M := by unfold measure_data_constant; rw [← hed, ← h_arg_12154, h_loc_14898]
  have intermediate_field_valuation_condition_holds_3 : sum_mul_map_sub_sum Q = e * (Int_100 * Q.D.lo) := by unfold sum_mul_map_sub_sum; rw [← hed, ← h_arg_12154]
  have h_lt_1201 : 0 < measure_data_constant Q := by rw [h_loc_9653]; exact mul_pos h_le_6593 (by linarith)
  have h_le_5723 : measure_data_constant Q ≤ M := by rw [h_loc_9653]; exact mul_le_of_le_one_left first_period_eq (by linarith)
  have h_le_8194 : M ≤ 2 * Q.AnalyticActionHypotheses * measure_data_constant Q := by rw [h_loc_9653]; linarith [mul_le_mul_of_nonneg_right homogeneous_pred first_period_eq]
  have h_loc_12016 : Q.D.lo ≤ g.β * Q.AnalyticActionHypotheses := Q.D.lo_le.trans Q.exp_factor_le_scale_sq.1
  have hle_130 : 0 < Q.D.lo := by linarith [Q.D.lower_scale_ge]
  have h_le_5677 : 0 ≤ sum_mul_map_sub_sum Q := by rw [intermediate_field_valuation_condition_holds_3]; exact mul_nonneg he0.le (mul_nonneg (by linarith) hle_130.le)
  have h_le_3280 : sum_mul_map_sub_sum Q ≤ M * Q.AnalyticActionHypotheses := by
    rw [intermediate_field_valuation_condition_holds_3]
    have a := mul_le_mul_of_nonneg_left h_loc_12016 (by linarith : (0 : ℝ) ≤ Int_100)
    have b : 0 ≤ Int_100 * Q.D.lo := mul_nonneg (by linarith) hle_130.le
    have c := mul_le_of_le_one_left b he1
    rw [h_loc_14898]; linarith
  have h_le_2160 : sum_mul_map_sub_sum Q ≤ M * Q.AnalyticActionHypotheses ^ 3 :=
    h_le_3280.trans (mul_le_mul_of_nonneg_left (hZ2.trans h_le_3042) first_period_eq)
  have h_loc_19907 : sc.T ^ (-20 : ℤ) ≤ δ := (zpow_neg_le_inv pol_110 (by norm_num)).trans h_loc_16901
  have h_le_889 : sc.T ^ (-9 : ℤ) ≤ δ := (zpow_neg_le_inv pol_110 (by norm_num)).trans h_loc_16901
  have h_le_7171 : (0 : ℝ) ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg adj_101.le _
  have h_loc_5686 : (0 : ℝ) ≤ sc.T ^ (-9 : ℤ) := zpow_nonneg adj_101.le _
  have h_loc_19411 : Q.D.o ≤ 20 * g.β * δ := by
    unfold ResidueMeasureParameters.o; exact mul_le_mul_of_nonneg_left h_loc_19907 (by linarith)
  have h_loc_22671 : Q.E.o ≤ 20 * g.β * δ := by
    unfold ResidueMeasureParameters.o; exact mul_le_mul_of_nonneg_left h_loc_19907 (by linarith)
  have h_ne_zero_1049 : 0 ≤ Q.D.o := by unfold ResidueMeasureParameters.o; exact mul_nonneg (by linarith) h_le_7171
  have h_le_2600 : 0 ≤ Q.E.o := by unfold ResidueMeasureParameters.o; exact mul_nonneg (by linarith) h_le_7171
  have h_le_7881 : Q.D.residue_measure_scale ≤ 4 * δ := by
    unfold ResidueMeasureParameters.residue_measure_scale; exact mul_le_mul_of_nonneg_left h_le_889 (by norm_num)
  have h_le_7306 : Q.E.residue_measure_scale ≤ 4 * δ := by
    unfold ResidueMeasureParameters.residue_measure_scale; exact mul_le_mul_of_nonneg_left h_le_889 (by norm_num)
  have h_le_4786 : 0 ≤ Q.D.residue_measure_scale := by unfold ResidueMeasureParameters.residue_measure_scale; exact mul_nonneg (by norm_num) h_loc_5686
  have h_le_1058 : ultrascale_radius_1 Q ≤ 2 * Q.AnalyticActionHypotheses * δ := by
    unfold ultrascale_radius_1; exact hyT.trans (mul_le_mul_of_nonneg_left h_loc_16901 (by linarith))
  have h_le_1360 : ultrascale_error Q ≤ 23 * M * Q.AnalyticActionHypotheses * δ := by
    unfold ultrascale_error
    rw [← h_arg_12154]
    have hX : Q.D.o + Q.D.lo * Q.measure_parameter + g.β * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) ≤
        23 * g.β * Q.AnalyticActionHypotheses * δ := by
      have a := mul_le_mul h_loc_12016 h_le_7163 h_ne_zero_1249 (mul_nonneg h_ne_zero_1056.le h_diff.le)
      have b : g.β * ((isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) ≤ g.β * (2 * Q.AnalyticActionHypotheses * δ) :=
        mul_le_mul_of_nonneg_left (hyT.trans (mul_le_mul_of_nonneg_left h_loc_16901 (by linarith))) h_ne_zero_1056.le
      have c := mul_le_mul_of_nonneg_left map_zeta_ratio (by positivity : (0 : ℝ) ≤ 20 * g.β * δ)
      linarith
    have := mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ Int_100)
    rw [h_loc_14898]; linarith
  have h_ne_zero_940 : ultrascale_ball_radius Q ≤ 27 * M * Q.AnalyticActionHypotheses ^ 2 * δ := by
    unfold ultrascale_ball_radius
    have a := mul_le_mul h_le_3280 h_loc_17884 hF0 (mul_nonneg first_period_eq h_diff.le)
    have b := mul_le_mul a h_le_7881 h_le_4786 (mul_nonneg (mul_nonneg first_period_eq h_diff.le) h_diff.le)
    have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ 23 * M * δ)
    linarith
  have h_loc_17390 : ultrascale_ball_parameter Q ≤ 6 * Q.AnalyticActionHypotheses * r := by
    unfold ultrascale_ball_parameter
    have h_measurable_7 := Q.E.integer_index_set.beta_le_mul
    have h_le_7560 : 0 < Q.E.integer_index_set.fin_100 := by linarith
    have h_le_1721 : 0 ≤ Q.E.hi := by linarith [Q.E.lower_scale_ge, Q.E.lo_le]
    have h_loc_24386 : 0 ≤ Q.E.hi * Q.measure_parameter + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) :=
      add_nonneg (mul_nonneg h_le_1721 h_ne_zero_1249) (mul_nonneg (mul_nonneg h_ne_zero_1056.le (sq_nonneg _)) h_loc_5160)
    have h_le_6741 : Q.E.hi * Q.measure_parameter + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ) ≤ 2 * g.β * Q.AnalyticActionHypotheses ^ 2 * δ := by
      have a := mul_le_mul Q.exp_factor_le_scale_sq.2 h_le_7163 h_ne_zero_1249 (mul_nonneg h_ne_zero_1056.le h_diff.le)
      have b := mul_le_mul_of_nonneg_left (sq_mul_zpow_le_inv pol_110) h_ne_zero_1056.le
      have blm_100 := mul_le_mul_of_nonneg_left h_loc_16901 h_ne_zero_1056.le
      have c := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ g.β * δ)
      have d := mul_le_mul_of_nonneg_left (map_zeta_ratio.trans hZ2) (by positivity : (0 : ℝ) ≤ g.β * δ)
      linarith
    have h_loc_23971 : 2 * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k : ℝ) ≤
        2 * Q.E.integer_index_set.fin_100 * (Q.E.hi * Q.measure_parameter + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) := by
      unfold ResidueMeasureParameters.measure_scale_4
      rcases eq_or_ne (Q.E.cur.k : ℝ) 0 with hk | hk
      · rw [hk, div_zero]; exact mul_nonneg (by linarith) h_loc_24386
      · exact le_of_eq (by rw [div_eq_iff hk]; ring)
    have combine_arithmetic_bounds : 2 * Q.E.integer_index_set.fin_100 * (Q.E.hi * Q.measure_parameter + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ)) ≤
        (2 * Q.AnalyticActionHypotheses * r * Q.E.integer_index_set.fin_100) ^ 2 := by
      have a := mul_le_mul_of_nonneg_left h_le_6741 (by linarith : (0 : ℝ) ≤ 2 * Q.E.integer_index_set.fin_100)
      have b := mul_le_mul_of_nonneg_left h_measurable_7 (by positivity : (0 : ℝ) ≤ 4 * Q.E.integer_index_set.fin_100 * Q.AnalyticActionHypotheses ^ 2 * δ)
      have e : (2 * Q.AnalyticActionHypotheses * r * Q.E.integer_index_set.fin_100) ^ 2 = 4 * Q.E.integer_index_set.fin_100 * Q.AnalyticActionHypotheses ^ 2 * δ * Q.E.integer_index_set.fin_100 := by
        rw [← rea_104]; ring
      linarith
    have hsq : √(2 * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k : ℝ)) ≤ 2 * Q.AnalyticActionHypotheses * r * Q.E.integer_index_set.fin_100 :=
      (Real.sqrt_le_sqrt (h_loc_23971.trans combine_arithmetic_bounds)).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h_diff.le) hr0) h_le_7560.le))
    have height_ratio_le : √(2 * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k : ℝ)) / Q.E.integer_index_set.fin_100 ≤ 2 * Q.AnalyticActionHypotheses * r := by
      rw [div_le_iff₀ h_le_7560]; exact hsq
    have h3 := mul_le_mul_of_nonneg_right map_zeta_ratio hr0
    linarith
  have h_le_1708 : measure_data_constant Q ^ 2 * ultrascale_radius_1 Q + 2 * measure_data_constant Q * ultrascale_ball_radius Q ≤ (11 * Q.AnalyticActionHypotheses ^ 2 * r * measure_data_constant Q) ^ 2 := by
    have hε0 := h_lt_1201.le
    have a := mul_le_mul_of_nonneg_left h_le_1058 (sq_nonneg (measure_data_constant Q))
    have b := mul_le_mul_of_nonneg_left h_ne_zero_940 (by linarith : 0 ≤ 2 * measure_data_constant Q)
    have c := mul_le_mul_of_nonneg_left h_le_8194 (by positivity : (0 : ℝ) ≤ 2 * measure_data_constant Q * 27 * Q.AnalyticActionHypotheses ^ 2 * δ)
    have hq : (0 : ℝ) ≤ δ * measure_data_constant Q ^ 2 := by positivity
    have d1 := mul_le_mul_of_nonneg_right ((hZ2.trans h_le_3042).trans h_le_3873) hq
    have d2 := mul_le_mul_of_nonneg_right h_le_3873 hq
    have d3 : (0 : ℝ) ≤ Q.AnalyticActionHypotheses ^ 4 * (δ * measure_data_constant Q ^ 2) := by positivity
    have e : (11 * Q.AnalyticActionHypotheses ^ 2 * r * measure_data_constant Q) ^ 2 = 121 * (Q.AnalyticActionHypotheses ^ 4 * (δ * measure_data_constant Q ^ 2)) := by rw [← rea_104]; ring
    linarith
  have h_loc_24654 : √(measure_data_constant Q ^ 2 * ultrascale_radius_1 Q + 2 * measure_data_constant Q * ultrascale_ball_radius Q) ≤ 11 * Q.AnalyticActionHypotheses ^ 2 * r * measure_data_constant Q :=
    (Real.sqrt_le_sqrt h_le_1708).trans_eq (Real.sqrt_sq (by positivity))
  have exists_square_parameter_configuration := residue_parameter_le_bilinear_bound Q hb
  have t1 : sum_mul_map_sub_sum Q * Q.measure_parameter ≤ M * Q.AnalyticActionHypotheses ^ 3 * r :=
    mul_le_mul h_le_2160 (h_le_7163.trans hδr) h_ne_zero_1249 (by positivity)
  have t2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o ≤ 20 * (M * Q.AnalyticActionHypotheses ^ 3 * r) := by
    have a := mul_le_mul h_loc_10729 h_loc_22671 h_le_2600 (by positivity)
    have b := mul_le_mul h_loc_9533 hδr prime_bound_le.le first_period_eq
    have c := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 20 * Q.AnalyticActionHypotheses ^ 3)
    linarith
  have hA : sum_mul_map_sub_sum Q * isi_100 (S.ControlledFiberMap Q.D.integer_index_set.X) + measure_data_constant Q * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ 2 * M * Q.AnalyticActionHypotheses ^ 2 := by
    have a := mul_le_mul h_le_3280 h_loc_17884 hF0 (mul_nonneg first_period_eq h_diff.le)
    have b := mul_le_mul h_le_5723 h_loc_17408 hy0 first_period_eq
    have c := mul_le_mul_of_nonneg_left hZ2 first_period_eq
    linarith
  have h_ne_zero_861 : 0 ≤ sum_mul_map_sub_sum Q * isi_100 (S.ControlledFiberMap Q.D.integer_index_set.X) + measure_data_constant Q * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) :=
    add_nonneg (mul_nonneg h_le_5677 hF0) (mul_nonneg h_lt_1201.le hy0)
  have matrix_submodule_bound_combined := mul_le_mul h_loc_17390 hA h_ne_zero_861 (by positivity : (0 : ℝ) ≤ 6 * Q.AnalyticActionHypotheses * r)
  have integral_base_of_positive_level := mul_le_mul h_le_6020 h_loc_24654 (Real.sqrt_nonneg _) (by linarith : (0 : ℝ) ≤ 2 * Q.AnalyticActionHypotheses)
  have u1 := mul_le_mul_of_nonneg_right h_le_8194 (by positivity : (0 : ℝ) ≤ Q.AnalyticActionHypotheses ^ 3 * r)
  have mem_subfield_of_algebraic_sequence := mul_le_mul_of_nonneg_right h_le_3873 (mul_nonneg hr0 h_lt_1201.le)
  have key : measure_data_constant Q * matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ measure_data_constant Q * (matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + 88 * (Q.AnalyticActionHypotheses ^ 4 * r)) := by
    linarith only [exists_square_parameter_configuration, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, u1, mem_subfield_of_algebraic_sequence]
  have hfin := le_of_mul_le_mul_left key h_lt_1201
  have f1 := mul_le_mul (h_loc_4571 4 (by norm_num)) h_loc_3239 hr0 h_loc_15170
  have f2 : (0 : ℝ) ≤ Q.AnalyticActionHypotheses ^ (1000 : ℝ) * δ ^ ((1 : ℝ) / 8) := mul_nonneg h_loc_15170 (Real.rpow_nonneg prime_bound_le.le _)
  linarith only [hfin, f1, f2]

end LocalPrimeData

theorem finite_type_comparison : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : LocallyPermutationInducedMap w.toExt)
    (p : PadicComplexValuation L) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) →
    matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + K * Q.AnalyticActionHypotheses ^ K * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro w sc g c σ₀ _ _ h_arg_11094 h_arg_10458 _ _ _ _ N _ Alg_100 _ C _ _ cp p S Q hb
  exact LocalPrimeData.sequence_pairing_estimate Q hb

end ExtendedRiemannHypothesis_1.GaloisAction
