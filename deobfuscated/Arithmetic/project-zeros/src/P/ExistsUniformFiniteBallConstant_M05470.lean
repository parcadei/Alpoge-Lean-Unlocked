module
public import P.CoordinateDerivationEstimates_M49040
public import P.FiniteProjectiveSetEstimate_M92779
public import P.SwapIntegerIndices_M82098
public import P.CoordinateDerivationBound_M79310
public import P.ScaledDepthWeightLowerBound_M87147
public import P.IntegralCoordinateCompatibility_M26011
public import P.ResidueBilinearLowerBound_M71638
public import P.IndexLeOfCoeffNotDvd_M58795
public import P.WeightedMatrixConditionResidue_M40657
public import P.ControlledFiberMapComparison_M81450
public import P.LeOfQuadraticBounds_M50749

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem exists_uniform_finite_ball_constant : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : LocallyPermutationInducedMap w.toExt)
    (p : PadicComplexValuation L) (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) (Q : UltrascaleBallData_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S),
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) ≤ matrix_family_bilinear_form Q.restricted_transcendental_parameter Q.residue_transcendental_parameter + K * Q.AnalyticActionHypotheses ^ K * (Q.measure_parameter + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ ist_101 ite_101 h_arg_11094 h_arg_10458 ite_102 fou_104 iterate_five_apply iterate_six_apply N mul_le_two_pow Alg_100 parameter_product_le_degree_1 C one_le_gamma_right gamma_le_two_pow cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : 0 < sc.T := by linarith
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_1699 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.log_terms_le_fractional_powers
    exact (one_le_pow₀ pol_110).trans h3
  have map_zeta_ratio : 1 ≤ Q.AnalyticActionHypotheses := Q.one_le_action_parameter
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 adj_101
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ pol_110
  have h_loc_6446 : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ adj_101.ne'
  have h_lt_49 : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.AnalyticActionHypotheses ≤ sc.T ^ 2 := by
    have h1 := Q.action_le_tenth_root
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have h_loc_22436 : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have h_le_1240 : A ≤ Q.AnalyticActionHypotheses ^ 3 := by rw [hA]; exact Q.pow_le.1
  have h_le_158 : A' ≤ Q.AnalyticActionHypotheses ^ 3 := by rw [hA']; exact Q.pow_le.2
  have h_loc_24499 : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have h_loc_4555 : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have h_lt_378 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_loc_24499]
  have h_loc_9862 : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, h_loc_4555]
  have h_loc_22684 : ∀ s z, TranscendentalParameter.estimate_of_single_depth_weight s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.restricted_transcendental_parameter =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit p.1.P).up Q.b s) z Q.D.coordinate_derivation := fun s z => by
    rw [(Q.coordinate_derivation_estimates s z).1]; push_cast; ring
  have h_loc_22192 : ∀ s z, TranscendentalParameter.estimate_of_single_depth_weight s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.residue_transcendental_parameter =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit p.1.P).up Q.b' s) z Q.E.coordinate_derivation := fun s z => by
    rw [(Q.coordinate_derivation_estimates s z).2]; push_cast; ring
  have h_le_7121 := Q.D.lower_scale_ge
  have h_le_3096 := Q.D.lo_le
  have h_le_828 := Q.D.exp_factor_le_scale_sq
  have h_loc_21110 := Q.E.lower_scale_ge
  have h_le_4664 := Q.E.lo_le
  have h_loc_17977 := Q.E.exp_factor_le_scale_sq
  obtain ⟨h_arg_3970, h_arg_10411⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨h_arg_5046, h_arg_5496⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨h_arg_6389, h_arg_8219⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have h_loc_22601 : 1 ≤ min A A' := le_min hA1 h_loc_22436
  have h_loc_1347 : min A A' ≤ A := min_le_left _ _
  have h_le_6786 : min A A' ≤ A' := min_le_right _ _
  have h_le_1713 : A * Q.D.hi ≤ h_arg_3970 := h_arg_10411 ▸ le_max_left _ _
  have h_le_1317 : A' * Q.E.hi ≤ h_arg_3970 := h_arg_10411 ▸ le_max_right _ _
  have h_le_3020 : h_arg_5046 ≤ A * Q.D.lo := h_arg_5496 ▸ min_le_left _ _
  have h_le_1753 : h_arg_5046 ≤ A' * Q.E.lo := h_arg_5496 ▸ min_le_right _ _
  have h_le_700 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right h_le_7121 (by linarith)
  have h_le_364 : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right h_loc_21110 (by linarith)
  have h_le_4073 : g.β ≤ h_arg_5046 := by
    rw [h_arg_5496]
    exact le_min ((le_mul_of_one_le_right h_ne_zero_1056.le hA1).trans h_le_700)
      ((le_mul_of_one_le_right h_ne_zero_1056.le h_loc_22436).trans h_le_364)
  have h_le_2800 : g.β ≤ h_arg_6389 := by rw [h_arg_8219]; exact le_mul_of_one_le_right h_ne_zero_1056.le h_loc_22601
  have h_le_2505 : h_arg_6389 ≤ h_arg_5046 := by
    rw [h_arg_8219, h_arg_5496]
    exact le_min ((mul_le_mul_of_nonneg_left h_loc_1347 h_ne_zero_1056.le).trans h_le_700)
      ((mul_le_mul_of_nonneg_left h_le_6786 h_ne_zero_1056.le).trans h_le_364)
  have h_le_2767 : h_arg_6389 ≤ g.β * A := by rw [h_arg_8219]; exact mul_le_mul_of_nonneg_left h_loc_1347 h_ne_zero_1056.le
  have h_le_1722 : h_arg_6389 ≤ g.β * A' := by rw [h_arg_8219]; exact mul_le_mul_of_nonneg_left h_le_6786 h_ne_zero_1056.le
  have h_le_8811 : h_arg_3970 ≤ g.β * Q.AnalyticActionHypotheses := by
    rw [h_arg_10411, hA, hA']
    exact max_le Q.scaled_endpoints_le.1 Q.scaled_endpoints_le.2
  have h_le_5232 : h_arg_3970 ≤ g.β * sc.T ^ 2 := h_le_8811.trans (mul_le_mul_of_nonneg_left hZT h_ne_zero_1056.le)
  have h_le_1680 : h_arg_3970 ≤ Fintype.card C / 2 * h_arg_5046 := by
    rw [h_arg_10411, h_arg_5496, hA, hA']
    exact Q.wide
  have h_lt_1089 : 0 < h_arg_5046 := by linarith
  have h_lt_1054 : 0 < h_arg_3970 := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h_le_1713
  have h_lt_1262 : 0 < h_arg_6389 := by linarith
  obtain ⟨HI, h_loc_7796⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_arg_3970 := ⟨h_arg_3970.toNNReal, Real.coe_toNNReal _ h_lt_1054.le⟩
  obtain ⟨galois_integral_coordinate, h_arg_688⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_arg_5046 := ⟨h_arg_5046.toNNReal, Real.coe_toNNReal _ h_lt_1089.le⟩
  obtain ⟨a₀, h_loc_5962⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_arg_6389 := ⟨h_arg_6389.toNNReal, Real.coe_toNNReal _ h_lt_1262.le⟩
  obtain ⟨δ, h_loc_23814⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨is_compatible_lie_extension, lie_103⟩ : ∃ r : ℝ, r = isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨threshold_subspace_1, h_loc_10578⟩ : ∃ r : ℝ, r = isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have h_le_6261 : is_compatible_lie_extension ≤ Q.AnalyticActionHypotheses := lie_103 ▸ Q.exists_uniform_weight_power_bound.1
  have h_le_5349 : threshold_subspace_1 ≤ Q.AnalyticActionHypotheses := h_loc_10578 ▸ Q.exists_uniform_weight_power_bound.2.1
  have h_le_8679 : 0 ≤ isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) := dist_nonneg
  have h_le_8425 : 0 ≤ isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) ≤ Q.AnalyticActionHypotheses := h_arg_13865.le_of_quadratic_bounds h_le_8679 Q.exists_uniform_weight_power_bound.1 map_zeta_ratio
  have h_loc_6260 : isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) ≤ Q.AnalyticActionHypotheses := h_arg_13865.le_of_quadratic_bounds h_le_8425 Q.exists_uniform_weight_power_bound.2.1 map_zeta_ratio
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 + 20 * Q.AnalyticActionHypotheses ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.AnalyticActionHypotheses + 1) * x ^ 8 := ⟨_, rfl⟩
  have h_loc_19411 : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold ResidueMeasureParameters.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_lt_49]
  have h_loc_22671 : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold ResidueMeasureParameters.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_lt_49]
  have h_loc_20097 : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_lt_49]
  have h_loc_23581 : 1 ≤ Q.AnalyticActionHypotheses ^ 3 := one_le_pow₀ map_zeta_ratio
  have h_loc_5468 : 0 ≤ x ^ 20 := by positivity
  have h_le_3716 : 0 ≤ x ^ 8 := by positivity
  have h_ne_zero_1049 : 0 ≤ Q.D.o := by rw [h_loc_19411]; positivity
  have h_le_2600 : 0 ≤ Q.E.o := by rw [h_loc_22671]; positivity
  have h_loc_3083 : A * Q.D.o ≤ o := by
    rw [h_loc_19411, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.AnalyticActionHypotheses ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_le_1240 (by positivity)
    have h2 : 0 ≤ h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 := by positivity
    linarith
  have h_le_7630 : A' * Q.E.o ≤ o := by
    rw [h_loc_22671, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.AnalyticActionHypotheses ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_le_158 (by positivity)
    have h2 : 0 ≤ h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 := by positivity
    linarith
  have h_le_8258 : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left h_ne_zero_1049 hA1) h_loc_3083
  have h_loc_13249 : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left h_le_2600 h_loc_22436) h_le_7630
  have h_le_1001 : 0 ≤ o := le_trans h_ne_zero_1049 h_le_8258
  have h_le_7030 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    h_arg_13865.log_one_add_le_sq_1 h_loc_22210 (NumberField.house_nonneg _) (Q.D.norm_embedding_le_mul_height_of_ne_zero v)
  have h_ne_29 : ∀ v v', Q.E.integer_index_set.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.measure_identity_1] at this
  have h_loc_5661 : ∀ v, Q.E.complex_vector_action v = Q.D.complex_vector_action v := fun v => by
    unfold ResidueMeasureParameters.complex_vector_action
    rw [Q.X_eq, Q.measure_identity_1, Q.matrix_eq_period_product]
  have h_loc_20973 : ∀ v, Q.E.ControlledFiberMap (fun o => (Q.E.complex_vector_action v o, Q.E.integer_index_set.T₀ o)) =
      Q.D.ControlledFiberMap (fun o => (Q.D.complex_vector_action v o, Q.D.integer_index_set.T₀ o)) := fun v => by
    show S.ControlledFiberMap _ = S.ControlledFiberMap _
    rw [h_loc_5661, Q.initial_scale_eq]
  have h_le_6484 : Q.E.ControlledFiberMap Q.E.Y = Q.D.ControlledFiberMap Q.D.Y := by
    show S.ControlledFiberMap _ = S.ControlledFiberMap _
    rw [Q.matrix_eq_period_product]
  obtain ⟨B, hB, h_loc_8599, height_bound_scaled_monomial⟩ := PlaceVolume_1.controlled_fiber_map_comparison Q.D
  have hB' : B.Is fun o => (Q.E.integer_index_set.X o, Q.E.integer_index_set.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.initial_scale_eq, Q.matrix_eq_period_product]; exact hB
  choose sum_mul_map_sub_sum intermediate_field_valuation_condition_holds_3 using Q.projective_residue_specialization
  have hinj : Function.Injective fun v => ((sum_mul_map_sub_sum v : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
    intro a a' h
    have h1 : Q.D.field_range_le_of_ratios_generate a = Q.D.field_range_le_of_ratios_generate a' := by rw [← (intermediate_field_valuation_condition_holds_3 a).1, ← (intermediate_field_valuation_condition_holds_3 a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨symmetric_shear_conjugation, hleft⟩ : ∃ symmetric_shear_conjugation : OnePoint (prime_field_alg_closure p.1.P) → C,
      ∀ v, symmetric_shear_conjugation ((sum_mul_map_sub_sum v : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (prime_field_alg_closure p.1.P)),
      V = Finset.univ.image fun v => ((sum_mul_map_sub_sum v : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := ⟨_, rfl⟩
  have h_loc_15925 : (OnePoint.infty : OnePoint (prime_field_alg_closure p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have h_loc_16101 : (HI : ℝ) ≤ V.card * galois_integral_coordinate / 2 := by
    rw [h_loc_7796, h_arg_688, hcard]; linarith
  obtain ⟨Fs, h_arg_8186⟩ : ∃ Fs : OnePoint (prime_field_alg_closure p.1.P) → S.R.F,
      Fs = fun z => Q.D.ControlledFiberMap (fun o => (Q.D.complex_vector_action (symmetric_shear_conjugation z) o, Q.D.integer_index_set.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, h_arg_12975⟩ : ∃ Φ : OnePoint (prime_field_alg_closure p.1.P) → S.R.F, Φ = fun z => S.dist_le_of_rare_residue_error (Q.xs (symmetric_shear_conjugation z)) := ⟨_, rfl⟩
  obtain ⟨eva_110, h_arg_12836⟩ : ∃ eva_110 : OnePoint (prime_field_alg_closure p.1.P) → S.R.F, eva_110 = fun z => S.dist_le_of_rare_residue_error (Q.us (symmetric_shear_conjugation z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.ControlledFiberMap Q.D.Y ⊞₂ Fs z = S.dist_le_of_rare_residue_error (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_8186, hleft]
    exact height_bound_scaled_monomial v
  have hΦ : ∀ z ∈ V, isi_100 (Φ z) ^ 2 = is_compatible_lie_extension := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_12975, hleft, lie_103, Q.residue_test_eq_base v]
  have hu : ∀ z ∈ V, isi_100 (eva_110 z) ^ 2 = threshold_subspace_1 := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_12836, hleft, h_loc_10578, Q.residue_test_eq_base_1 v]
  have he : ∀ z ∈ V, matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) ≤ matrix_family_bilinear_form (Φ z) (eva_110 z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_12975, h_arg_12836, hleft]
    exact le_of_eq (Q.independent_sum_matrix_estimate v).symm
  have h_loc_6851 : isi_100 Q.restricted_transcendental_parameter ^ 2 ≤ is_compatible_lie_extension + o₁ := by
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := Q.square_corner_bounds Q.D.c₀
    have h := Q.D.integer_shift_estimate (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
    rw [(Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀))).1, lie_103, ho₁]
    rw [h_loc_20097] at h
    have h2 : (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.AnalyticActionHypotheses + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_le_3716
    linarith
  have h_loc_10874 : isi_100 Q.residue_transcendental_parameter ^ 2 ≤ threshold_subspace_1 + o₁ := by
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := Q.square_corner_bounds_1 Q.D.c₀
    have h := Q.E.integer_shift_estimate (Q.D.ul Q.D.c₀) (h_ne_29 Q.D.c₀) (hh Q.D.c₀) V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
    rw [(Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀))).2.1, h_loc_10578, ho₁]
    rw [h_loc_20097] at h
    have h2 : (isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.AnalyticActionHypotheses + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_le_3716
    linarith
  have h_loc_14662 : (HI : ℝ) * Q.D.measure_normalization_constant - o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • Q.D.ControlledFiberMap Q.D.Y) Q.restricted_transcendental_parameter - Q.restricted_transcendental_parameter.coefficient_bound_of_algebraic_independence := by
    have ht := hcoe HI
    rw [h_loc_7796] at ht
    have h_le_7181 : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_le_7181).trans h_le_1713
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_le_5232.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.coordinate_derivation_bound_2 _ h1 h2 h3
    have hl := h_arg_13865.single_depth_weight_nsmul _ hnpos _ h_loc_22684 (s := OnePoint.infty) (com_125.Field.subspace_bound_condition.frobenius_up_infty (p.1.P : ℕ) Q.b)
      (Q.D.ControlledFiberMap Q.D.Y) HI Q.D.measure_normalization_constant (Q.D.o - Q.D.coordinate_derivation.coefficient_bound_of_algebraic_independence) (by linarith)
    rw [h_loc_24499] at hl
    have con_105 : Q.restricted_transcendental_parameter.coefficient_bound_of_algebraic_independence = A * Q.D.coordinate_derivation.coefficient_bound_of_algebraic_independence := by rw [hA]; exact Q.coordinate_derivation_bound.1
    rw [con_105]
    linarith
  have h_loc_6724 : (HI : ℝ) * Q.E.measure_normalization_constant - o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • Q.D.ControlledFiberMap Q.D.Y) Q.residue_transcendental_parameter - Q.residue_transcendental_parameter.coefficient_bound_of_algebraic_independence := by
    have ht := h_loc_9862 HI
    rw [h_loc_7796] at ht
    have h_le_5890 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_le_5890).trans h_le_1317
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_le_5232.trans (le_mul_of_one_le_right (by positivity) h_loc_22436)
    have hc := Q.E.coordinate_derivation_bound_2 _ h1 h2 h3
    rw [h_le_6484] at hc
    have hl := h_arg_13865.single_depth_weight_nsmul _ h_lt_378 _ h_loc_22192 (s := OnePoint.infty) (com_125.Field.subspace_bound_condition.frobenius_up_infty (p.1.P : ℕ) Q.b')
      (Q.D.ControlledFiberMap Q.D.Y) HI Q.E.measure_normalization_constant (Q.E.o - Q.E.coordinate_derivation.coefficient_bound_of_algebraic_independence) (by linarith)
    rw [h_loc_4555] at hl
    have con_105 : Q.residue_transcendental_parameter.coefficient_bound_of_algebraic_independence = A' * Q.E.coordinate_derivation.coefficient_bound_of_algebraic_independence := by rw [hA']; exact Q.coordinate_derivation_bound.2
    rw [con_105]
    linarith
  have h_mem_2495 : ∀ z ∈ V, (galois_integral_coordinate : ℝ) * Q.D.mem_span_variables_of_constant_coeff_zero - o ≤ TranscendentalParameter.estimate_of_single_depth_weight z (galois_integral_coordinate • Fs z) Q.restricted_transcendental_parameter := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_8186, hleft]
    have ht := hcoe galois_integral_coordinate
    rw [h_arg_688] at ht
    have h1 : ((galois_integral_coordinate / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.controlled_fiber_estimate v _ h1
    have hl := h_arg_13865.single_depth_weight_nsmul _ hnpos _ h_loc_22684 (intermediate_field_valuation_condition_holds_3 v).1 _ galois_integral_coordinate Q.D.mem_span_variables_of_constant_coeff_zero Q.D.o hc
    rw [h_loc_24499] at hl
    linarith
  have h_mem_2557 : ∀ z ∈ V, (galois_integral_coordinate : ℝ) * Q.E.mem_span_variables_of_constant_coeff_zero - o ≤ TranscendentalParameter.estimate_of_single_depth_weight z (galois_integral_coordinate • Fs z) Q.residue_transcendental_parameter := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_8186, hleft]
    have ht := h_loc_9862 galois_integral_coordinate
    rw [h_arg_688] at ht
    have h1 : ((galois_integral_coordinate / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.controlled_fiber_estimate v _ h1
    rw [h_loc_20973 v] at hc
    have hl := h_arg_13865.single_depth_weight_nsmul _ h_lt_378 _ h_loc_22192 (intermediate_field_valuation_condition_holds_3 v).2 _ galois_integral_coordinate Q.E.mem_span_variables_of_constant_coeff_zero Q.E.o hc
    rw [h_loc_4555] at hl
    linarith
  have h_mem_2194 : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * is_compatible_lie_extension - o ≤ TranscendentalParameter.estimate_of_single_depth_weight z ((δ * a₀) • Φ z) Q.restricted_transcendental_parameter := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_12975, hleft]
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := Q.square_corner_bounds v
    have ht := hcoe (δ * a₀)
    have global_bound_of_local_estimates : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * h_arg_6389 := by rw [NNReal.coe_mul, h_loc_23814, h_loc_5962]
    rw [global_bound_of_local_estimates] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.integer_index_set.fin_100 := by
      rw [ht, Q.coefficient_eq_beta_1, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left h_lt_1262.le hx2).trans h_le_2767
    have hc := Q.D.integral_coordinate_estimate_2 (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ h_ne_zero_1096 hpr (Q.xs v) trace_bound_of_entry_bounds _ h1
    rw [Q.residue_test_eq_base v, h_loc_20097, ← lie_103] at hc
    have hl := h_arg_13865.single_depth_weight_nsmul _ hnpos _ h_loc_22684 (intermediate_field_valuation_condition_holds_3 v).1 _ (δ * a₀) is_compatible_lie_extension
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_loc_24499, ht, global_bound_of_local_estimates] at hl
    rw [global_bound_of_local_estimates]
    have hE : A * (x ^ 2 * h_arg_6389 / A * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * h_arg_6389 * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * h_arg_6389 * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (isi_100 (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) + 1) ≤ Q.AnalyticActionHypotheses + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have abv_100 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_lt_1262.le h_le_3716)
      linarith
    have ho' : h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.AnalyticActionHypotheses ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_mem_519 : ∀ z ∈ V, (a₀ : ℝ) * threshold_subspace_1 - o ≤ TranscendentalParameter.estimate_of_single_depth_weight z (a₀ • eva_110 z) Q.residue_transcendental_parameter := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_arg_12836, hleft]
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := Q.square_corner_bounds_1 v
    have ht := h_loc_9862 a₀
    rw [h_loc_5962] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.integer_index_set.fin_100 := by
      rw [ht, Q.coefficient_eq_beta, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.integral_coordinate_estimate_2 (Q.D.ul v) (h_ne_29 v) (hh v) v (by rw [Q.measure_identity_1]) V₀ h_ne_zero_1096 hpr (Q.us v) trace_bound_of_entry_bounds _ h1
    rw [Q.residue_test_eq_base_1 v, h_loc_20097, ← h_loc_10578] at hc
    have hl := h_arg_13865.single_depth_weight_nsmul _ h_lt_378 _ h_loc_22192 (intermediate_field_valuation_condition_holds_3 v).2 _ a₀ threshold_subspace_1
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [h_loc_4555, ht] at hl
    have hE : A' * (h_arg_6389 / A' * (isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        h_arg_6389 * (isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : h_arg_6389 * (isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 := by
      have h5 : isi_100 (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀)) + 1 ≤ Q.AnalyticActionHypotheses + 1 := by linarith
      have abv_100 := mul_le_mul_of_nonneg_left h5 (mul_nonneg h_lt_1262.le h_le_3716)
      linarith
    have ho' : h_arg_6389 * (Q.AnalyticActionHypotheses + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.AnalyticActionHypotheses ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_loc_9158 : ∀ m : ℝ, 0 ≤ m → h_arg_3970 * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_le_5232 hm)
  have h_loc_19045 : -(HI : ℝ) * (Q.D.mem_span_variables_of_constant_coeff_zero + Q.D.measure_normalization_constant) - o ≤
      (HI : ℝ) * matrix_family_bilinear_form Q.restricted_transcendental_parameter (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (S.dist_le_of_rare_residue_error (B.exi_106 w.W))) := by
    have hneg := Q.D.residue_bilinear_lower_bound B hB
    rw [← (Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error (B.exi_106 w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_lt_1054.le
    have h2 := h_loc_9158 _ h_ne_zero_1049
    rw [h_loc_7796]
    linarith
  have h_loc_19552 : -(HI : ℝ) * (Q.E.mem_span_variables_of_constant_coeff_zero + Q.E.measure_normalization_constant) - o ≤
      (HI : ℝ) * matrix_family_bilinear_form Q.residue_transcendental_parameter (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (S.dist_le_of_rare_residue_error (B.exi_106 w.W))) := by
    have hneg := Q.E.residue_bilinear_lower_bound B hB'
    rw [← (Q.backward_orbit_bilinear_bound (S.dist_le_of_rare_residue_error (B.exi_106 w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_lt_1054.le
    have h2 := h_loc_9158 _ h_le_2600
    rw [h_loc_7796]
    linarith
  have h_lt_134 : 0 < galois_integral_coordinate := by rw [← NNReal.coe_pos, h_arg_688]; exact h_lt_1089
  have h_lt_446 : 0 < HI := by rw [← NNReal.coe_pos, h_loc_7796]; exact h_lt_1054
  have h_lt_109 : 0 < δ := by rw [← NNReal.coe_pos, h_loc_23814]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, h_loc_23814, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have h_lt_1036 : 0 < a₀ := by rw [← NNReal.coe_pos, h_loc_5962]; exact h_lt_1262
  have h_le_7866 : a₀ ≤ galois_integral_coordinate := by rw [← NNReal.coe_le_coe, h_loc_5962, h_arg_688]; exact h_le_2505
  have key := finite_projective_set_estimate (K := prime_field_alg_closure p.1.P) (M := S.R) (p.1.P : ℕ) V h_loc_15925 hq galois_integral_coordinate HI δ a₀ h_lt_134 h_lt_446 h_loc_16101
    h_lt_109 hδ1 h_lt_1036 h_le_7866 h_le_1001 h_le_7030 h_loc_8599 Fs Φ eva_110 hFs Q.D.mem_span_variables_of_constant_coeff_zero Q.D.measure_normalization_constant Q.E.mem_span_variables_of_constant_coeff_zero Q.E.measure_normalization_constant is_compatible_lie_extension threshold_subspace_1
    (matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (Q.xs Q.D.c₀)) (S.dist_le_of_rare_residue_error (Q.us Q.D.c₀))) hΦ hu he Q.residue_parameter_transcendental.1 Q.residue_parameter_transcendental.2 h_loc_6851 h_loc_10874
    h_loc_14662 h_loc_6724 h_mem_2495 h_mem_2557 h_mem_2194 h_mem_519 h_loc_19045 h_loc_19552
  rw [h_loc_23814, h_loc_5962] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := h_arg_13865.block_evaluation_bound hx0 hx1 map_zeta_ratio (by rw [lie_103]; positivity) (by rw [h_loc_10578]; positivity) h_le_6261 h_le_5349 h_ne_zero_1056
    h_le_2800 Q.parameter_nonneg_3
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end ExtendedRiemannHypothesis_1.GaloisAction
