module

public import P.CoordinateDerivationEstimates_M49040
public import P.CoordinateDerivationBound_M79310
public import P.IntegralCoordinateCompatibility_M26011
public import P.IndexLeOfCoeffNotDvd_M58795
public import P.SwapIntegerIndices_M82098
public import P.WeightedMatrixConditionResidue_M40657
public import P.Prime_NNReal_M91942
public import P.LocalExponentSumSubCorrection_M59763
public import P.ExistsFiniteFiberOffExceptionalSet_M92744
public import P.HundredLeThirtiethPower_M88706
public import P.AnalyticMeasureParameterBound_M34667
public import P.FiltrationSplitIff_M66584

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PlaceMeasure_5

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p}

theorem le_sqrt_mul_rpow_of_sq_le {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem le_of_square_error {n x AnalyticActionHypotheses T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (h_le_452 : 1 ≤ AnalyticActionHypotheses) (hT : 100 ≤ T) (h_loc_21712 : x ^ 2 ≤ AnalyticActionHypotheses)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * AnalyticActionHypotheses := by
  have h_loc_20097 : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h_loc_5160 : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := le_sqrt_mul_rpow_of_sq_le hx h_le_452 h_loc_21712
  have h2 : n ^ 2 ≤ (2 * AnalyticActionHypotheses) ^ 2 := by nlinarith
  nlinarith

end PlaceMeasure_5

open PlaceMeasure_5 in
theorem exists_uniform_ball_constant : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : LocallyPermutationInducedMap w.toExt)
    (p : PadicComplexValuation L) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + K * Q.AnalyticActionHypotheses ^ K * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ ist_101 ite_101 h_arg_11094 h_arg_10458 ite_102 fou_104 iterate_five_apply iterate_six_apply N mul_le_two_pow Alg_100 parameter_product_le_degree_1 C one_le_gamma_right gamma_le_two_pow cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hθ₀ := Q.parameter_nonneg_3
  have h_le_452 := Q.one_le_action_parameter
  have h_loc_24386 : 0 ≤ Q.measure_parameter + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices h_loc_3471 : matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤
      matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + 100 * Q.AnalyticActionHypotheses ^ 6 * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have abv_100 : Q.AnalyticActionHypotheses ^ 6 ≤ Q.AnalyticActionHypotheses ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h_le_452 (by norm_num)
    have hXe : 0 ≤ (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg h_loc_24386 _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left abv_100 (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := Q.square_corner_bounds Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    com_125.Field.Quantitative_1.subspace_bound_condition.LogarithmicBound.log_one_add_le_sq_2 hT (NumberField.house_nonneg _) (Q.D.norm_embedding_le_mul_height_of_ne_zero _)
  have h_le_3980 := ResidueMeasureParameters.integer_shift_estimate (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
  have h_loc_10796 := ResidueMeasureParameters.residue_square_estimate (D := Q.E) Q.u' Q.field_condition_at
  have hnx := Q.exists_uniform_weight_power_bound.1
  have hny := Q.exists_uniform_weight_power_bound.2.2
  have h_le_668 : isi_100 Q.D.coordinate_derivation ≤ 2 * Q.AnalyticActionHypotheses := le_of_square_error (matrix_norm_nonneg _) (matrix_norm_nonneg _) h_le_452 hT hnx h_le_3980
  have h_le_7144 : isi_100 Q.E.coordinate_derivation ≤ 2 * Q.AnalyticActionHypotheses := le_of_square_error (matrix_norm_nonneg _) (matrix_norm_nonneg _) h_le_452 hT hny h_loc_10796
  have h_le_6385 : isi_100 Q.restricted_transcendental_parameter = isi_100 Q.D.coordinate_derivation := (Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error Q.u')).1
  have h_mem_1763 : isi_100 Q.residue_transcendental_parameter = isi_100 Q.E.coordinate_derivation := (Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error Q.u')).2.1
  have h_loc_18170 := le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) h_le_452 hnx
  have h_le_1447 := le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) h_le_452 hny
  rcases le_or_gt 1 (Q.measure_parameter + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (abs_bilinear_form_le_1 Q.restricted_transcendental_parameter Q.residue_transcendental_parameter)).2
    have h2 := (abs_le.mp (abs_bilinear_form_le_1 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u'))).1
    rw [h_le_6385, h_mem_1763] at h1
    have hXe : 1 ≤ (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.AnalyticActionHypotheses * Q.AnalyticActionHypotheses ≤ Q.AnalyticActionHypotheses ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ h_le_452 (by norm_num)
    have hp1 : isi_100 Q.D.coordinate_derivation * isi_100 Q.E.coordinate_derivation ≤ 2 * Q.AnalyticActionHypotheses * (2 * Q.AnalyticActionHypotheses) :=
      mul_le_mul h_le_668 h_le_7144 (matrix_norm_nonneg _) (by linarith)
    have hp2 : isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) * isi_100 (S.dist_le_of_rare_residue_error Q.u') ≤ Q.AnalyticActionHypotheses * Q.AnalyticActionHypotheses :=
      mul_le_mul h_loc_18170 h_le_1447 (matrix_norm_nonneg _) (by linarith)
    have h_diff : 0 ≤ Q.AnalyticActionHypotheses ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe h_diff
    nlinarith
  ·
    have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.log_terms_le_fractional_powers.1.2.2.2.1
    have h_ne_zero_1056 : 0 < g.β := g.beta_condition
    have hlt_103 := g.inv_sq_pos
    have h_le_6654 : g.β ≤ Q.E.integer_index_set.fin_100 := Q.E.integer_index_set.beta_le_mul
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_le_5498 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have h_loc_2515 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have h_le_6880 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have h_loc_7424 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have h_le_6615 : 0 < Real.exp (-g.η) := Real.exp_pos _
    have h_loc_6085 : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hle_130 : 0 ≤ Q.E.lo := by linarith [Q.E.lower_scale_ge]
    have hlt_200 : 0 ≤ Q.E.hi := hle_130.trans Q.E.lo_le
    have h_lt_244 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.AnalyticActionHypotheses :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le h_loc_7424).trans Q.scaled_endpoints_le.2
    have hZT : Q.AnalyticActionHypotheses ≤ sc.T ^ 2 := by
      refine Q.action_le_tenth_root.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, h_cont_15⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_le_6615.le⟩, rfl⟩
    obtain ⟨h_arg_5516, h_le_8613⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, h_ne_zero_1056.le⟩, rfl⟩
    obtain ⟨scale_tolerance, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, hle_130⟩, rfl⟩
    have h_le_5931 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_cont_15, NNReal.coe_one]; exact h_loc_6085
    have h_ne_zero_1249 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_15]; exact h_le_6615
    have h_loc_9496 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_le_5931
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * scale_tolerance) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, h_cont_15, hloc]
      norm_cast
    obtain ⟨ε, h_loc_25206⟩ : ∃ e : ℝ≥0, e = (1 - θ) * h_arg_5516 := ⟨_, rfl⟩
    have h_loc_4254 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [h_loc_25206, NNReal.coe_mul, NNReal.coe_sub h_le_5931.le, NNReal.coe_one, h_cont_15, h_le_8613]
    have hε0 : 0 < ε := by
      rw [h_loc_25206]; exact mul_pos h_loc_9496 (by rw [← NNReal.coe_pos, h_le_8613]; exact h_ne_zero_1056)
    have h_lt_435 : ε / (1 - θ) = h_arg_5516 := by rw [h_loc_25206, mul_div_cancel_left₀ _ h_loc_9496.ne']
    have h_loc_24212 : (t : ℝ) ≤ g.β * Q.AnalyticActionHypotheses := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg h_loc_7424 hle_130) h_loc_6085.le).trans h_lt_244
    obtain ⟨V₁, hV₁, h_arg_9968, h_arg_13162⟩ := Q.square_corner_bounds_1 Q.v₁
    rw [← Q.measure_identity_1] at h_arg_9968
    have hOr : ∀ q, 2 * ultrascale_ball_index sc g ≤ q → S.res.valuation_neighborhood_condition Q.E.cur.D.exi_107 OnePoint.infty q ≤ Q.E.measure_scale_4 Q.measure_parameter :=
      fun q hq => ResidueMeasureParameters.galois_approximation_of_index_set (D := Q.E) Q.v₁ V₁ hV₁ h_arg_9968 (Q.us Q.v₁) h_arg_13162 Q.measure_parameter hθ₀ Q.bilinear_form_le q hq
    have matrix_comparison_of_local_data : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have h_le_7560 : 0 < Q.E.integer_index_set.fin_100 := by linarith
    have h_le_6885 : 0 ≤ Q.E.measure_scale_4 Q.measure_parameter := by
      unfold ResidueMeasureParameters.measure_scale_4
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have h_loc_20097 : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have h_loc_19907 : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨mem_of_compatible_ring_lift, h_ne_zero_940⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.measure_parameter + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100)) + g.β * (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100 ^ 2) := ⟨_, rfl⟩
    have h_le_5606 : 0 ≤ Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100) := by positivity
    have h_le_3479 : 0 ≤ g.β * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100 ^ 2) := by positivity
    have h_le_6713 : 0 ≤ g.β * (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := matrix_norm_nonneg (S.dist_le_of_rare_residue_error Q.u'); positivity
    have h_le_4687 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.measure_parameter + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100)) := by positivity
    have hY : Q.E.ControlledFiberMap Q.E.Y = Q.D.ControlledFiberMap Q.D.Y := by simp only [ResidueMeasureParameters.ControlledFiberMap, Q.matrix_eq_period_product]
    have h_loc_22671 : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_loc_19411 : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_loc_10110 : Q.E.residue_measure_scale = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_loc_8256 : Q.D.residue_measure_scale = 4 * sc.T ^ (-9 : ℤ) := rfl
    have h_loc_13900 : Q.residue_transcendental_parameter = (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit p.1.P) (M := S.R))^[Q.b'] Q.E.coordinate_derivation := rfl
    have h_loc_17812 : Q.restricted_transcendental_parameter = (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit p.1.P) (M := S.R))^[Q.b] Q.D.coordinate_derivation := rfl
    have hg1 : (t : ℝ) * (Q.E.measure_constant_1 + Q.measure_parameter) / θ - mem_of_compatible_ring_lift ≤
        TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (θ⁻¹ • (t • Q.D.ControlledFiberMap Q.D.Y)) Q.residue_transcendental_parameter := by
      have hs : θ⁻¹ • (t • Q.D.ControlledFiberMap Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * scale_tolerance) • Q.D.ControlledFiberMap Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ h_ne_zero_1249.ne']
      have eva_108 : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, h_loc_13900, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.local_weight_eq_mul_of_rank_eq, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.backward_orbit_infty,
        mul_div_cancel_left₀ _ eva_108]
      have hei_109 := ResidueMeasureParameters.integer_index_ratio_bound (D := Q.E) hOr scale_tolerance hloc.le
      rw [hY, hloc, h_loc_22671] at hei_109
      have e1 : (t : ℝ) * (Q.E.measure_constant_1 + Q.measure_parameter) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.measure_constant_1 + Q.measure_parameter) := by
        rw [div_eq_iff (by rw [h_cont_15]; exact h_le_6615.ne'), htc, h_cont_15]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left hei_109 h_loc_7424
      linarith [h_ne_zero_940, h_le_3479, h_le_6713]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * isi_100 (S.dist_le_of_rare_residue_error Q.u') ^ 2 - mem_of_compatible_ring_lift ≤
        TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty ((ε / (1 - θ)) • S.dist_le_of_rare_residue_error Q.u') Q.residue_transcendental_parameter := by
      rw [h_lt_435, h_le_8613, h_loc_13900, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.local_weight_eq_mul_of_rank_eq, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.backward_orbit_infty]
      have h_loc_6168 : ((h_arg_5516 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, h_le_8613]
        norm_cast
      have h_mem_890 : ((h_arg_5516 / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.integer_index_set.fin_100 := by
        rw [h_loc_6168]
        exact (div_le_self h_ne_zero_1056.le h_loc_2515).trans h_le_6654
      have h_loc_19040 := ResidueMeasureParameters.swapped_index_neighborhood_estimate (D := Q.E) hOr Q.u' Q.field_condition_at _ h_mem_890
      rw [h_loc_6168] at h_loc_19040
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * isi_100 (S.dist_le_of_rare_residue_error Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100 ^ 2)) =
          g.β * isi_100 (S.dist_le_of_rare_residue_error Q.u') ^ 2 - g.β * (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100 ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * isi_100 (S.dist_le_of_rare_residue_error Q.u') ^ 2 -
              g.β * (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.measure_scale_4 Q.measure_parameter / (Q.E.cur.k * Q.E.integer_index_set.fin_100 ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left h_loc_19040 h_loc_7424
      rw [e2] at this
      linarith
    have hg3 : matrix_family_bilinear_form (t • Q.D.ControlledFiberMap Q.D.Y) (S.dist_le_of_rare_residue_error Q.u') ≤ (t : ℝ) * (Q.E.measure_constant_1 + Q.measure_parameter) := by
      have h_lt_369 : matrix_family_bilinear_form (Q.D.ControlledFiberMap Q.D.Y) (S.dist_le_of_rare_residue_error Q.u') ≤ Q.E.measure_constant_1 + Q.measure_parameter := by
        rw [matrix_family_pairing_comm]
        exact ((S.weighted_matrix_condition_residue_1 Q.valuation_matrix_bound_6 Q.log_exp_bound Q.valuation_log_compatible Q.weighted_matrix_condition_1).2.1).trans_le Q.output_form_y_le
      rw [bilinear_form_smul_left]
      exact mul_le_mul_of_nonneg_left h_lt_369 (NNReal.coe_nonneg t)
    have h_le_4488 : dist (Q.residue_transcendental_parameter.exi_113 OnePoint.infty) (S.dist_le_of_rare_residue_error Q.u') ≤
        Q.E.residue_measure_scale + √(2 * Q.E.measure_scale_4 Q.measure_parameter / Q.E.cur.k) / Q.E.integer_index_set.fin_100 := by
      rw [h_loc_13900, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.exi_113, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.backward_orbit_infty]
      exact ResidueMeasureParameters.swap_integer_indices (D := Q.E) hOr Q.u' Q.field_condition_at
    have h_loc_4271 := com_125.Field.subspace_bound_condition.local_exponent_sum_sub_correction _ OnePoint.infty θ ε h_ne_zero_1249 h_le_5931 hε0 hg1 hg2 hg3 h_le_4488
    have h_loc_15024 := S.masked_pair_compatibility Q.valuation_matrix_bound_6 Q.log_exp_bound Q.valuation_log_compatible
    have h_loc_8599 : Mri_100.compatible_ring_filtrations (t • Q.D.ControlledFiberMap Q.D.Y) (t • S.dist_le_of_rare_residue_error Q.log_growth_bound_1) := h_loc_15024.smul t
    have hk : Mri_100.weighted_witt_matrix_condition (t • Q.D.ControlledFiberMap Q.D.Y) (t • S.dist_le_of_rare_residue_error Q.log_growth_bound_1) (S.dist_le_of_rare_residue_error Q.u') :=
      Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 h_loc_15024 (S.weighted_matrix_condition_residue_1 Q.valuation_matrix_bound_6 Q.log_exp_bound Q.valuation_log_compatible Q.weighted_matrix_condition_1).1 t
    have hζ : isi_100 Q.residue_transcendental_parameter ^ 2 ≤ isi_100 (S.dist_le_of_rare_residue_error Q.u') ^ 2 + (isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [h_mem_1763]; exact h_loc_10796
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have h_loc_12750 : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have h_le_1202 : Q.D.hi ≤ t₂ := by
      rw [h_loc_12750, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have h_loc_16433 : (1 : ℝ) ≤ t₂ := h_le_1699.trans (Q.D.lower_scale_ge.trans (Q.D.lo_le.trans h_le_1202))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [h_loc_12750]
      exact (div_le_self (NNReal.coe_nonneg t) h_le_5498).trans
        (h_loc_24212.trans (mul_le_mul_of_nonneg_left hZT h_ne_zero_1056.le))
    have h_loc_19268 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.measure_normalization_constant - Q.D.o) ≤
        TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • Q.D.ControlledFiberMap Q.D.Y) Q.restricted_transcendental_parameter - Q.restricted_transcendental_parameter.coefficient_bound_of_algebraic_independence := by
      rw [Q.coordinate_derivation_bound.1, h_loc_17812, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.local_weight_eq_mul_of_rank_eq, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.backward_orbit_infty, ← ht₂]
      have hinf := ResidueMeasureParameters.coordinate_derivation_bound_2 (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_loc_16433)
        h_le_1202 hT₂
      have := mul_le_mul_of_nonneg_left hinf h_le_6880
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.projective_residue_specialization Q.D.c₀
    have hlo_133 : dist (Q.restricted_transcendental_parameter.exi_113 (s₀ : OnePoint (prime_field_alg_closure p.1.P))) (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ Q.D.residue_measure_scale := by
      rw [h_loc_17812, com_125.Field.Quantitative_1.subspace_bound_condition.PrimeWeights_1.exi_113, hs₀]
      exact ResidueMeasureParameters.integral_coordinate_compatibility (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
    have hβ' : -((t : ℝ) * (Q.D.measure_normalization_constant + Q.measure_parameter)) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (t • S.dist_le_of_rare_residue_error Q.log_growth_bound_1) := by
      have hkx := S.weighted_matrix_condition_residue_1 Q.valuation_matrix_bound_6 Q.log_exp_bound Q.valuation_log_compatible Q.weighted_input_at_y
      have hsum := (Mri_100.IntegrableFunctions_2.filtration_split_iff h_loc_15024 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.measure_normalization_constant + Q.measure_parameter) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.log_growth_bound_1) := by
        have := hkx.2.1
        have := Q.input_form_y_le
        linarith
      rw [matrix_family_bilinear_form_smul_right]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.measure_normalization_constant + Q.measure_parameter) = -((t : ℝ) * (Q.D.measure_normalization_constant + Q.measure_parameter)) by ring]
    rw [sub_sub] at h_loc_4271
    have hlo_119 : (ε : ℝ) * matrix_family_bilinear_form Q.residue_transcendental_parameter Q.restricted_transcendental_parameter ≤ ε * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') +
        (t : ℝ) * (Q.D.measure_normalization_constant + Q.measure_parameter) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.measure_normalization_constant - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (isi_100 (t • Q.D.ControlledFiberMap Q.D.Y) + ε * isi_100 (S.dist_le_of_rare_residue_error Q.u')) +
        isi_100 Q.restricted_transcendental_parameter * √((ε : ℝ) ^ 2 * ((isi_100 (S.dist_le_of_rare_residue_error Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (mem_of_compatible_ring_lift + isi_100 (t • Q.D.ControlledFiberMap Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.measure_scale_4 Q.measure_parameter / Q.E.cur.k) / Q.E.integer_index_set.fin_100))) :=
      com_125.Field.subspace_bound_condition.swap _ OnePoint.infty (s₀ : OnePoint (prime_field_alg_closure p.1.P)) ε h_loc_8599 hk h_loc_4271 hζ
        Q.residue_parameter_transcendental.1 h_loc_19268 hlo_133 hβ'
    rw [gauss_valuation_smul] at hlo_119
    have h_loc_195 : isi_100 Q.restricted_transcendental_parameter = isi_100 Q.D.coordinate_derivation := h_le_6385
    have h_le_2609 : isi_100 Q.restricted_transcendental_parameter ≤ 2 * Q.AnalyticActionHypotheses := by rw [h_loc_195]; exact h_le_668
    have h_loc_12245 : isi_100 (Q.D.ControlledFiberMap Q.D.Y) ^ 2 ≤ Q.AnalyticActionHypotheses := Q.residue_model_values_eq.2
    have hnum := ExponentialBounds_1.analytic_measure_parameter_bound (Or := Q.E.measure_scale_4 Q.measure_parameter) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      h_ne_zero_1056 h_le_6654 h_le_452 hT hθ₀ hX1 hlt_103 g.scale_eq_4 Q.inv_eta_le (NNReal.coe_nonneg t) h_loc_24212 h_le_6880 Q.pow_le.1 h_loc_7424
      Q.pow_le.2 hle_130 (by linarith [h_lt_244]) hlt_200 Q.exp_factor_le_scale_sq.2 matrix_comparison_of_local_data rfl (matrix_norm_nonneg _) hny (matrix_norm_nonneg _) h_loc_12245
      (matrix_norm_nonneg _) h_le_2609 h_loc_4254 h_ne_zero_940
    have h_loc_11712 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.measure_normalization_constant - Q.D.o) =
        (t : ℝ) * Q.D.measure_normalization_constant - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [h_loc_12750, h_loc_19411, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * matrix_family_bilinear_form Q.residue_transcendental_parameter Q.restricted_transcendental_parameter ≤
        ε * (matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') + 100 * Q.AnalyticActionHypotheses ^ 6 * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [h_loc_11712] at hlo_119
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [matrix_family_pairing_comm]
    exact h2

end ExtendedRiemannHypothesis_1.GaloisAction
