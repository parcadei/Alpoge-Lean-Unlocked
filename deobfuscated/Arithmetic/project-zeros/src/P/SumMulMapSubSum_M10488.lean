module
public import P.CoordinateDerivationEstimates_M49040
public import P.CoordinateDerivationBound_M79310
public import P.IntegralCoordinateCompatibility_M26011
public import P.ScaledDepthWeightLowerBound_M87147
public import P.IndexLeOfCoeffNotDvd_M58795
public import P.SwapIntegerIndices_M82098
public import P.WeightedMatrixConditionResidue_M40657
public import P.Prime_NNReal_M91942
public import P.LocalExponentSumSubCorrection_M59763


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

def sum_mul_map_sub_sum (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def measure_data_constant (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def ultrascale_radius_1 (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def ultrascale_error (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.measure_parameter + g.β * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def ultrascale_ball_radius (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  ultrascale_error Q + sum_mul_map_sub_sum Q * isi_100 (S.ControlledFiberMap Q.D.integer_index_set.X) * Q.D.residue_measure_scale

def ultrascale_ball_parameter (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ :=
  Q.E.residue_measure_scale + √(2 * Q.E.measure_scale_4 Q.measure_parameter / Q.E.cur.k) / Q.E.integer_index_set.fin_100

theorem up_zero (P : Nat.Primes) (j : ℕ) :
    (residue_backward_orbit P).up j ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = ((0 : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := com_125.Field.subspace_bound_condition.frobenius_up_coe (K := prime_field_alg_closure P) (p := (P : ℕ)) j (0 : prime_field_alg_closure P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem backward_orbit_infty (P : Nat.Primes) (j : ℕ) : (residue_backward_orbit P).up j OnePoint.infty = OnePoint.infty := rfl

theorem left_exceptional_set_eq_lift (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) (s : OnePoint (prime_field_alg_closure p.1.P)) :
    Q.restricted_transcendental_parameter.exi_113 s = Q.D.coordinate_derivation.exi_113 ((residue_backward_orbit p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact com_125.Field.subspace_bound_condition.period_pair_map_eq (K := prime_field_alg_closure p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.coordinate_derivation s

theorem right_exceptional_set_eq_lift (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) (s : OnePoint (prime_field_alg_closure p.1.P)) :
    Q.residue_transcendental_parameter.exi_113 s = Q.E.coordinate_derivation.exi_113 ((residue_backward_orbit p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact com_125.Field.subspace_bound_condition.period_pair_map_eq (K := prime_field_alg_closure p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.coordinate_derivation s

theorem one_le_residue_beta (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power] : (1 : ℝ) ≤ sc.T)).trans D.log_terms_le_fractional_powers.1.2.2.2.1

theorem zpow_neg_le_inv {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem sq_mul_zpow_le_inv {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have adj_101 : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ adj_101]
    norm_num
  rw [h]
  exact zpow_neg_le_inv hT (by norm_num)

theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem residue_parameter_le_bilinear_bound (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    measure_data_constant Q * matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ measure_data_constant Q * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error Q.u') +
      (sum_mul_map_sub_sum Q * Q.measure_parameter + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      ultrascale_ball_parameter Q * (sum_mul_map_sub_sum Q * isi_100 (S.ControlledFiberMap Q.D.integer_index_set.X) + measure_data_constant Q * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))) +
      isi_100 Q.residue_transcendental_parameter * √(measure_data_constant Q ^ 2 * ultrascale_radius_1 Q + 2 * measure_data_constant Q * ultrascale_ball_radius Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_1699 : 1 ≤ g.β := one_le_residue_beta Q.D
  have hlt_103 : 0 < g.η := g.inv_sq_pos
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have h_loc_11322 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.lower_scale_ge
  have hle_130 : 0 < Q.D.lo := by linarith
  have h_loc_20097 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have h_loc_19411 : 0 ≤ Q.D.o := by
    unfold ResidueMeasureParameters.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, h_cont_15⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨h_arg_3589, h_le_5151⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, hle_130.le⟩, rfl⟩
  obtain ⟨recursive_bound_iff_norm_le, admissible_forms_criterion⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨ModularBranchData, h_mem_1963⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨h_arg_456, h_loc_13359⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have h_loc_8522 : (ModularBranchData : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [h_mem_1963]; norm_cast
  have h_loc_17381 : (h_arg_456 : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [h_loc_13359]; norm_cast
  have h_ne_zero_1249 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_15]; exact Real.exp_pos _
  have h_le_5931 : θ < 1 := by
    rw [← NNReal.coe_lt_coe, h_cont_15, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have h_ne_zero_749 : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h_ne_zero_1249).ne'
  have h_ne_zero_1186 : 0 < ModularBranchData := by rw [← NNReal.coe_pos, h_loc_8522]; linarith
  have h_lt_181 : 0 < h_arg_456 := by rw [← NNReal.coe_pos, h_loc_17381]; linarith
  have h_lt_869 : 0 < recursive_bound_iff_norm_le := by rw [← NNReal.coe_pos, admissible_forms_criterion]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (ModularBranchData * h_arg_3589) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (ModularBranchData * recursive_bound_iff_norm_le) := ⟨_, rfl⟩
  have aev_102 : (s : ℝ) = sum_mul_map_sub_sum Q := by
    unfold sum_mul_map_sub_sum; rw [hs, NNReal.coe_mul, NNReal.coe_mul, h_cont_15, h_loc_8522, h_le_5151]
  have h_loc_4254 : (ε : ℝ) = measure_data_constant Q := by
    unfold measure_data_constant
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub h_le_5931.le, NNReal.coe_one, h_cont_15, h_loc_8522, admissible_forms_criterion]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt h_le_5931) (mul_pos h_ne_zero_1186 h_lt_869)
  have h_le_5898 : Q.D.field_range_le_of_ratios_generate Q.D.c₀ = ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    unfold ResidueMeasureParameters.field_range_le_of_ratios_generate; rw [Q.D.vanishes_at_base, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.vanishes_at_base, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, h_ne_zero_1096, hpr, hx⟩ := Q.square_corner_bounds Q.D.c₀
  have h_loc_5396 : Mri_100.compatible_ring_filtrations (S.ControlledFiberMap Q.D.integer_index_set.X) (S.dist_le_of_rare_residue_error Q.measure_element) := ExtendedRiemannHypothesis_1.EquivariantResidueModel.masked_pair_compatibility S Q.matrix_galois_condition Q.auxiliary_galois_condition Q.compatible_pair
  have hkx := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 S Q.matrix_galois_condition Q.auxiliary_galois_condition Q.compatible_pair Q.weighted_input_at_x
  have hku := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 S Q.matrix_galois_condition Q.auxiliary_galois_condition Q.compatible_pair Q.weighted_output_at_x
  have h1 : (s : ℝ) * (Q.D.measure_constant_1 + Q.measure_parameter) / θ - ultrascale_error Q ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (θ⁻¹ • (s • S.ControlledFiberMap Q.D.integer_index_set.X)) Q.restricted_transcendental_parameter := by
    have he : θ⁻¹ • (s • S.ControlledFiberMap Q.D.integer_index_set.X) = ModularBranchData • (h_arg_3589 • S.ControlledFiberMap Q.D.integer_index_set.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_1249.ne', one_mul]
    rw [he, h_mem_1963, (Q.coordinate_derivation_estimates _ _).1, up_zero]
    have hc : (h_arg_3589 : ℝ) * Q.D.measure_constant_1 - Q.D.o ≤
        TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (h_arg_3589 • S.ControlledFiberMap Q.D.integer_index_set.X) Q.D.coordinate_derivation :=
      Q.D.scaled_depth_weight_lower_bound h_arg_3589 (by rw [h_le_5151])
    have h_le_6621 : (s : ℝ) * (Q.D.measure_constant_1 + Q.measure_parameter) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.measure_constant_1 + Q.measure_parameter)) := by
      rw [div_eq_iff h_ne_zero_749, hs, NNReal.coe_mul, NNReal.coe_mul, h_loc_8522, h_le_5151]; ring
    rw [h_le_6621]
    rw [h_le_5151] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have abv_100 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [matrix_norm_nonneg (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))])) h_loc_20097)
    unfold ultrascale_error
    linarith
  have intertwine_transformed_operator : ε / (1 - θ) = ModularBranchData * recursive_bound_iff_norm_le := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt h_le_5931).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 - ultrascale_error Q ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) ((ε / (1 - θ)) • S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) Q.restricted_transcendental_parameter := by
    rw [intertwine_transformed_operator, NNReal.coe_mul, h_loc_8522, admissible_forms_criterion, mul_smul, h_mem_1963, (Q.coordinate_derivation_estimates _ _).1, up_zero]
    have hc := Q.D.integral_coordinate_estimate_2 (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_ne_zero_1096 hpr (Q.xs Q.D.c₀) hx recursive_bound_iff_norm_le
      (by rw [admissible_forms_criterion]; exact Q.D.integer_index_set.beta_le_mul)
    rw [h_le_5898, admissible_forms_criterion] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have abv_100 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.measure_parameter) :=
      mul_nonneg (by linarith) (add_nonneg h_loc_19411 (mul_nonneg hle_130.le Q.parameter_nonneg_3))
    unfold ultrascale_error
    linarith
  have h3 : matrix_family_bilinear_form (s • S.ControlledFiberMap Q.D.integer_index_set.X) (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.measure_constant_1 + Q.measure_parameter) := by
    rw [bilinear_form_smul_left, matrix_family_pairing_comm, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.input_form_x_le s.2
  have h4 : dist (Q.restricted_transcendental_parameter.exi_113 ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))) (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ Q.D.residue_measure_scale := by
    rw [left_exceptional_set_eq_lift, up_zero, ← h_le_5898]
    exact Q.D.integral_coordinate_compatibility (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ h_ne_zero_1096 hpr _ hx
  have h_loc_4271 := com_125.Field.subspace_bound_condition.local_exponent_sum_sub_correction (p.1.P : ℕ) ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) θ ε h_ne_zero_1249 h_le_5931 hε0
    h1 h2 h3 h4
  have h_loc_4210 : (ε : ℝ) * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 - ultrascale_ball_radius Q ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (s • S.ControlledFiberMap Q.D.integer_index_set.X ⊞₂ ε • S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) Q.restricted_transcendental_parameter -
        TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (s • S.ControlledFiberMap Q.D.integer_index_set.X) Q.restricted_transcendental_parameter := by
    have hle : (ε : ℝ) * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 - ultrascale_ball_radius Q ≤
        (ε : ℝ) * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 - ultrascale_error Q - isi_100 (s • S.ControlledFiberMap Q.D.integer_index_set.X) * Q.D.residue_measure_scale := by
      rw [gauss_valuation_smul]
      unfold ultrascale_ball_radius
      rw [← aev_102]
      linarith
    exact hle.trans h_loc_4271
  have hζ : isi_100 Q.restricted_transcendental_parameter ^ 2 ≤ isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 + ultrascale_radius_1 Q := by
    rw [(Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error Q.u')).1]
    unfold ultrascale_radius_1
    exact Q.D.integer_shift_estimate (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ h_ne_zero_1096 hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / h_arg_456 := ⟨_, rfl⟩
  have hst : s = h_arg_456 * t := by rw [ht, mul_div_assoc', eq_div_iff h_lt_181.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, h_loc_17381]
  have intermediate_field_valuation_condition_holds_3 : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := aev_102
  have h_le_6012 : Q.E.hi ≤ t := by
    have h := hb
    rw [← intermediate_field_valuation_condition_holds_3, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := le_trans (h_le_1699.trans (Q.E.lower_scale_ge.trans Q.E.lo_le)) h_le_6012
  have polynomial_criterion_of_level_bounds : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 h_loc_11322
  have h_ne_zero_1119 : (s : ℝ) ≤ g.β * Q.AnalyticActionHypotheses := by
    rw [intermediate_field_valuation_condition_holds_3]
    have h_le_4756 : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) hle_130.le
    have hd := mul_le_of_le_one_left hc h_le_4756
    linarith [Q.scaled_endpoints_le.1]
  have hZT : Q.AnalyticActionHypotheses ≤ sc.T ^ 2 := by
    have h := Q.action_le_tenth_root
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.measure_normalization_constant - Q.E.o ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • S.ControlledFiberMap Q.D.integer_index_set.X) Q.E.coordinate_derivation - Q.E.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
    have h := Q.E.fiber_map_derivation_error t (by exact_mod_cast mem_base_of_mem_dvr_localizations) h_le_6012 htT
    rw [Q.X_eq] at h
    exact h
  have h_loc_19268 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.measure_normalization_constant - Q.E.o) ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (s • S.ControlledFiberMap Q.D.integer_index_set.X) Q.residue_transcendental_parameter - Q.residue_transcendental_parameter.coefficient_bound_of_algebraic_independence := by
    rw [hst, mul_smul, h_loc_13359, (Q.coordinate_derivation_estimates _ _).2, up_zero, Q.coordinate_derivation_bound.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, h_arg_9968, hx₁⟩ := Q.square_corner_bounds_1 Q.v₁
  have h_loc_8321 := h_arg_9968
  rw [← Q.measure_identity_1] at h_loc_8321
  have hlo_133 : dist (Q.residue_transcendental_parameter.exi_113 OnePoint.infty) (S.dist_le_of_rare_residue_error Q.u') ≤ ultrascale_ball_parameter Q := by
    rw [right_exceptional_set_eq_lift, backward_orbit_infty]
    exact Q.E.swap_integer_indices (fun q hq => Q.E.galois_approximation_of_index_set Q.v₁ V₁ hV₁ h_loc_8321 (Q.us Q.v₁) hx₁ Q.measure_parameter
      Q.parameter_nonneg_3 Q.bilinear_form_le q hq) Q.u' Q.field_condition_at
  have hβ' : -((s : ℝ) * (Q.E.measure_normalization_constant + Q.measure_parameter)) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error Q.u') (s • S.dist_le_of_rare_residue_error Q.measure_element) := by
    have hsum := (h_loc_5396.filtration_split_iff (S.dist_le_of_rare_residue_error Q.u')).1 hku.1
    have hip : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error Q.u') (S.ControlledFiberMap Q.D.integer_index_set.X) ≤ Q.E.measure_normalization_constant + Q.measure_parameter := by rw [hku.2.1]; exact Q.output_form_x_le
    have h7 : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error Q.u') (S.dist_le_of_rare_residue_error Q.measure_element) = -matrix_family_bilinear_form (S.dist_le_of_rare_residue_error Q.u') (S.ControlledFiberMap Q.D.integer_index_set.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [matrix_family_bilinear_form_smul_right, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have hlo_119 := com_125.Field.subspace_bound_condition.swap (p.1.P : ℕ) ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) OnePoint.infty ε
    (h_loc_5396.smul s) (Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 h_loc_5396 hkx.1 s) h_loc_4210 hζ Q.residue_parameter_transcendental.2 h_loc_19268 hlo_133 hβ'
  have key : (ε : ℝ) * matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter ≤ (ε : ℝ) * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error Q.u') (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.measure_normalization_constant + Q.measure_parameter) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.measure_normalization_constant - Q.E.o) +
      ultrascale_ball_parameter Q * (isi_100 (s • S.ControlledFiberMap Q.D.integer_index_set.X) + (ε : ℝ) * isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))) +
      isi_100 Q.residue_transcendental_parameter * √((ε : ℝ) ^ 2 * ultrascale_radius_1 Q + 2 * (ε : ℝ) * ultrascale_ball_radius Q) := hlo_119
  rw [gauss_valuation_smul, matrix_family_pairing_comm (S.dist_le_of_rare_residue_error Q.u')] at key
  rw [← h_loc_4254, ← aev_102]
  have h_loc_22842 : (s : ℝ) * Q.E.measure_normalization_constant = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.measure_normalization_constant) := by rw [← htc]; ring
  linarith

end LocalPrimeData

end ExtendedRiemannHypothesis_1.GaloisAction
