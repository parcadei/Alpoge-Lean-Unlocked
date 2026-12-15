module
public import P.ExistsUniformPairingConstants_M03475
public import P.ExistsUniformPrimeThresholds_M88318
public import P.GaloisProfileBaseChangeBound_M98304
public import P.ExistsUniformGaloisMeasureConstants_M30789
public import P.UltrascalePowerEstimate_M96223
public import P.UltrascalePowerBoundsMono_M20950
public import P.PrimeParameterGrowthBound_M92027
public import P.ExponentialScaleEstimate_M80253
public import P.MulPowLeOfMulLe_M96708
public import P.EllipticRelationDescent_M21508
public import P.WeightCoordinatesTwentieth_M82979

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1

open Classical

theorem galois_entropy_of_residue_measure (hH : com_125.galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ExtendedRiemannHypothesis_1.FiniteEntropy_1.galois_profile_base_change_bound := by
  obtain ⟨h_arg_10854, hB⟩ := ExtendedRiemannHypothesis_1.Base.exists_uniform_pairing_constants hH hT
  obtain ⟨h_arg_8928, h_arg_6517, K, hK1, hW⟩ := exists_uniform_galois_measure_constants hH
  refine ⟨max h_arg_10854 h_arg_8928, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨bounded_projection_weight, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_lt_394 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨h_arg_4863, h_lt_236, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) h_lt_394 (by norm_num) le_rfl
  obtain ⟨C, C', h_le_745, hC', hB⟩ := hB (C₂ + 4)
  have analytic_geometry : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A theta_pos_1
  obtain ⟨Ab, h_loc_23078⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_le_6413 : 28 ≤ Ab := by rw [h_loc_23078]; linarith [abs_nonneg A, abs_nonneg C₁]
  have h_le_3898 : C₀ ≤ Ab := by rw [h_loc_23078, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, h_loc_13043, hB⟩ := hB ϑ Ab theta_pos_1
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have h_loc_4302 : 1 ≤ P := by omega
  obtain ⟨h_arg_11831, h_arg_12690⟩ : ∃ h_arg_11831 : ℕ, h_arg_11831 = max h_arg_6517 1 := ⟨_, rfl⟩
  have h_le_1842 : 1 ≤ h_arg_11831 := by rw [h_arg_12690]; exact le_max_right _ _
  have h_le_2517 : h_arg_6517 ≤ h_arg_11831 := by rw [h_arg_12690]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = h_arg_4863 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (h_arg_11831 * b₀) (2 * Ab)), lt_max_of_lt_left h_loc_13043, ?_⟩
  intro a
  obtain ⟨h_arg_1218, coordinate_transform, hB⟩ := hB a
  obtain ⟨b, noe_100⟩ : ∃ b : ℝ, b = b₀ + |a| + |h_arg_1218| + 2 * h_arg_4863 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, h_mem_621⟩ : ∃ cS : ℕ, cS = bounded_projection_weight + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * h_arg_4863 + |h_arg_1218| + 2 * |C₁| + 20, max coordinate_transform (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨h_arg_8240, hB⟩ := hB B
  obtain ⟨h_arg_4969, -, hS⟩ := ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ultrascale_power_estimate h_arg_11831 cS ϑ (10 ^ 6 * (C + P + 2)) B theta_pos_1 h_le_1842 (by omega)
  obtain ⟨h_arg_14120, hN⟩ := FiniteLogarithmicBounds.eventually_rpow_ge theta_pos_1 (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max h_arg_8240 (max h_arg_4969 h_arg_14120), ?_⟩
  intro x hx η h_le_3190 h_loc_18965 n hn1 hn2
  have h_loc_6434 : h_arg_14120 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_loc_23044, h_loc_9271⟩ := hN x h_loc_6434
  have h_le_4468 : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_23044
  have h_le_7075 : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_loc_23044
  have h_loc_16694 : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h_loc_23044
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h_loc_23044
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have h_loc_24771 : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := h_loc_9271.trans hn1
  have h_loc_18914 : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_loc_24771
  have hlo_169 : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) h_loc_24771
  have four_mul_sq_le_size : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_24771
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have h_loc_10648 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h_loc_6540 : 1 ≤ n := by omega
  have h_loc_7159 : (1 : ℝ) ≤ n := by exact_mod_cast h_loc_6540
  have h_lt_325 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h_loc_13417 : η ≤ x ^ (-(2 * Ab)) :=
    h_loc_18965.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h_loc_9397 : η ≤ x ^ (-hb) := h_loc_18965.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_mem_2507 : η ≤ x ^ (-((h_arg_11831 : ℝ) * b₀)) :=
    h_loc_18965.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_3190
  have h_le_7752 : η ≤ x⁻¹ := by
    refine h_loc_13417.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_loc_23530 : η ≤ 1 / 10 ^ 4 := h_le_7752.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_4468)
  have h_le_3447 : η ≤ 1 := by linarith
  obtain ⟨ScaleDominates, eq, eq₁, h_le_6909, h_arg_13605, heq, h_arg_3235, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η h_le_3190 h_loc_9397 n hn1 hn2
  obtain ⟨h_le_1469, h_loc_17468⟩ := FiniteLogarithmicBounds.one_le_ceil_inv (n := n) h_loc_6540 h_lt_236.le
  obtain ⟨h_loc_13632, h2b⟩ := FiniteLogarithmicBounds.pow_clog_bounds h_loc_10648 h_loc_4302
  obtain ⟨matrix_comparison_of_local_data, hX⟩ := FiniteLogarithmicBounds.floor_log_exp_bounds (n := n) h_loc_6540 h_lt_236.le hlt_103 h_le_3447
  have h_le_2076 : h_arg_4863 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by rw [noe_100, hb₀]; positivity
  have admissible_forms_criterion : 2 * h_arg_4863 + |h_arg_1218| + 14 ≤ b := by rw [noe_100, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have h_lt_479 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have h_le_5766 : b₀ ≤ b := by rw [noe_100]; linarith [abs_nonneg a, abs_nonneg h_arg_1218]
  have hab : a ≤ b := by rw [noe_100, hb₀]; linarith [abs_nonneg C₁, abs_nonneg h_arg_1218, le_abs_self a]
  have h_le_2558 : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    h_loc_18914.trans ((le_self_pow₀ h_loc_7159 (by omega)).trans h_loc_13632)
  have log_height_le_of_size_bound := FiniteLogarithmicBounds.dyadic_log_growth_bound hx3 h_loc_6540 hnx h_lt_236.le analytic_geometry h_loc_16694 hP2 h2b h_le_2076
  have hnm := FiniteLogarithmicBounds.power_growth_estimate_2 (κ := ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊) (N := ScaleDominates) (by linarith) h_loc_6540 hnx h_lt_236.le h_loc_17468
    h_arg_13605 hC' h_le_7075 admissible_forms_criterion
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ h_lt_325)]
  have h_le_267 : Nonempty (bounded_configuration_type (1 / 20) n (Nat.clog 2 (n ^ P))) := nonempty_bounded_configuration h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × finite_family_type_1 (Fin ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ × Fin ScaleDominates) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, h_le_2558⟩, ((⟨0, h_le_1469⟩, ⟨0, h_le_6909⟩), Classical.choice h_le_267))⟩,
    fun α => indexed_scale_count η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => family_coordinate_le_rank _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact approximation_data_of_small_beta hlt_103 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := dyadic_configuration_exp_bound (Φ := Fin ⌈((n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ × Fin ScaleDominates) (h₀ := Nat.clog 2 (n ^ P)) hlt_103 h_loc_23530 h_loc_6540
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact FiniteLogarithmicBounds.elliptic_relation_descent (by linarith) h_loc_6540 hnx h_lt_236.le analytic_polynomial_condition_of_special_linear h_loc_17468 h_arg_13605 hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ h_lt_325]
  · exact (FiniteLogarithmicBounds.prime_parameter_growth_bound hK1 hC' h_loc_6540 (by linarith)).2
  intro w sc h hs aev_102
  subst aev_102
  have hsB : UltrascalePowerBounds ce coordinate_transform B x sc h := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 (le_max_left _ _) hs
  have hsS : UltrascalePowerBounds ce (cS * ⌈b⌉₊) B x sc h := ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 h_lt_479 h_le_5766 hab
    h_le_3190 h_mem_2507 hnm.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hsS.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  have h_loc_16353 : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) h_le_3732
      linarith [Real.exp_one_lt_d9, sc.hundred_le_thirtieth_power]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h_loc_3151 := ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ScaleStepHypotheses.mono hx1 (show bounded_projection_weight ≤ cS by omega) h_le_2517 le_rfl hSt
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := FiniteLogarithmicBounds.sqrt_ceil_error_bound hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have orbit_height := FiniteLogarithmicBounds.exponential_scale_estimate (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ h_lt_236.le four_mul_sq_le_size h_arg_3235 (Real.exp_pos _) hX hG
  have h_loc_19040 := FiniteLogarithmicBounds.logarithmic_parameter_estimate_2 hx1 h_loc_6540 hnx hK1 hlo_169 hP1 hP2 h_loc_13632 h2b hC₀.ge h_le_3898 hlt_103 h_loc_13417
  have hei_109 := FiniteLogarithmicBounds.logarithmic_parameter_estimate_1 hx1 (by linarith) hKx hnx h2b hP2 h_loc_23078.ge hlt_103 h_loc_13417
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ × Fin ScaleDominates) := ⟨(⟨0, h_le_1469⟩, ⟨0, h_le_6909⟩)⟩
  refine ⟨FiniteLogarithmicBounds.log_scale_le_multiple_log_two pol_110 h_le_3732 (show cg + 1 ≤ cS by omega) hSt.mul_log_height_le_dim h_loc_10648, ?_⟩
  refine FiniteLogarithmicBounds.error_bound_mono_1 log_height_linear_family (FiniteLogarithmicBounds.prime_parameter_growth_bound hK1 hC' h_loc_6540 (by linarith)).1 le_rfl hcop.2.1
    (h_loc_19040.trans (Real.rpow_le_rpow_of_exponent_le h_loc_7159 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (hei_109.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (h_arg_11094 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (NaturalMatrixEmbedding := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (h_arg_120 := C' * sc.n * Real.log sc.n)
      hx1 h_loc_3151 ⟨by linarith, by norm_num, by norm_num, hlt_103, by linarith, h_loc_6540, matrix_comparison_of_local_data⟩ matrix_comparison_of_local_data (hX.trans log_height_le_of_size_bound.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?polynomial_bound_transform ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?prime_power_residue_family hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos h_loc_7159 (by linarith)) (heq2.trans log_height_le_of_size_bound.1) heq (orbit_height.2.2.2.trans heq)
      (by rw [weight_coordinates_twentieth]; exact orbit_height.1) orbit_height.2.1 orbit_height.2.2.1
      (FiniteLogarithmicBounds.scaled_log_sq_le_nat_sq hx3 hnx h_loc_6540 analytic_geometry heq2 h_le_3732 pol_110 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h log_height_le_of_size_bound.2.1
      (FiniteLogarithmicBounds.analytic_slice_on_ball_1 hx3 hnx h_loc_6540 h2b h_loc_16353 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (h_loc_19040.trans (Real.rpow_le_one_of_one_le_of_nonpos h_loc_7159 (neg_nonpos.mpr (abs_nonneg _))))
      (hei_109.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le log_height_linear_family) (Nat.cast_nonneg _)) (sq_nonneg _)) h_lt_325
  case polynomial_bound_transform =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-h_arg_4863))⁻¹ ^ 2⌉₊ × Fin ScaleDominates) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 log_height_linear_family
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) h_lt_325
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) h_lt_325
  case prime_power_residue_family =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h_lt_325)]
    exact le_of_eq (by ring)

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
