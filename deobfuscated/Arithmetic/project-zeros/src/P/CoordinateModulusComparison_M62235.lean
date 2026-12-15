module

public import P.PairedCoordinateValue_M45825
public import P.ThresholdConstraintSubspace_M61589
public import P.ResidueErrorProjectionEq_M58109
public import P.UniformizationOfEncodingBounds_M69489
public import P.FiniteTypeOfOpenFiberPoint_M62123
public import P.BilinearFormLowerBound_M83736
public import P.UniformizationWeightedBound_M47864
public import P.WeightedMatrixConditionResidue_M40657
public import P.NormalizeEqSelfOfZero_M27767
public import P.MapToResidueFieldSmul_M56492
public import P.GaloisFieldMeasureCondition_M09036
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.BoundedParameterSetOfLoc_M68071
public import P.Place_M18843
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem coordinate_modulus_comparison (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (t : ℝ), 0 ≤ t → t ≤ E.A → E.P ^ r ∣ q' → (r : ℝ) ≤ E.Z ^ 3 →
    ∀ (a : galois_weight_type L) (k₁ : κ), E.EncodingSizeBounds m a q →
      E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r (X k₁)))) - E.g.β * (E.Z ^ k)⁻¹ ≤
          E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul (E.P ^ r) X SiegelGeometryCoreHypotheses)) ∧
        -(E.g.β * (E.Z ^ k)⁻¹) ≤ E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (t.toNNReal • E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul (E.P ^ r) X SiegelGeometryCoreHypotheses)) := by
  intro infinite_place_bounds_1 k
  obtain ⟨k', c₁, h_mem_2089⟩ := rare_residue_pairing_bound (L := L) (infinite_place_bounds_1 + 5) (k + 1)
  obtain ⟨c₂, h_loc_6445⟩ := exists_uniform_different_bound_1 (L := L)
  refine ⟨max (max c₁ c₂) (infinite_place_bounds_1 + k + 10), ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r t exc_101 htA hr h_linIndep_34 a k₁ h_loc_15316
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_13482 : E.AffineRelationSystem (infinite_place_bounds_1 + k + 10) := hE.mono (le_max_right _ _)
  have hcR : infinite_place_bounds_1 + k + 10 ≤ E.nat_matrix_to_real := h_loc_13482.1
  have hZT : E.Z ^ (infinite_place_bounds_1 + k + 10) ≤ E.sc.T := h_loc_13482.2.1
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : 0 < E.Z := by linarith
  have map_zeta_ratio : 1 ≤ E.Z := by linarith
  have pol_110 : 1 ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < E.sc.T := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have he0 : 0 < E.sc.e := E.sc.ramification_index_pos
  have h_le_4907 : 0 < E.sc.τ := E.sc.tau_pos
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have h_le_5581 : ∀ j, j ≤ infinite_place_bounds_1 + k + 10 → E.Z ^ j ≤ E.sc.T := fun j hj =>
    (pow_le_pow_right₀ map_zeta_ratio hj).trans hZT
  have h_le_6929 : E.Z ≤ E.sc.T := by simpa using h_le_5581 1 (by omega)
  have hε : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 3))⁻¹ := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
      E.log_terms_le_fractional_powers.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
    have h2 : (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (k + 3))⁻¹ := by
      rw [show k + 5 = (k + 3) + 2 by omega, pow_add E.sc.T (k + 3) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have h3 : (E.sc.T ^ (k + 3))⁻¹ ≤ (E.Z ^ (k + 3))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ h_diff.le h_le_6929 _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 5))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (E.sc.T ^ (k + 3))⁻¹ := h2
      _ ≤ _ := h3
  have h_le_6597 : E.sc.e ≤ (E.Z ^ (k + 3))⁻¹ :=
    (le_mul_of_one_le_right he0.le (one_le_pow₀ pol_110)).trans hε
  set ρ : ℝ := (E.Z ^ (k + 1))⁻¹ with hρ
  set σ : ℝ := (E.Z ^ k)⁻¹ with hσ
  have h_lt_505 : 0 ≤ ρ := by positivity
  have h_loc_18175 : E.Z ^ 2 * (E.Z ^ (k + 3))⁻¹ = ρ := by
    rw [hρ, show k + 3 = (k + 1) + 2 by omega, pow_add E.Z (k + 1) 2, mul_inv]
    field_simp
  have h_le_916 : E.Z * (E.Z ^ (k + 3))⁻¹ ≤ ρ := by
    rw [← h_loc_18175]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have h_le_4420 : 6 * ρ ≤ σ := by
    rw [hρ, hσ, pow_succ, mul_inv]
    have hi : 6 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff]; linarith
    have := inv_nonneg.2 (pow_nonneg h_diff.le k)
    nlinarith
  have h_loc_6005 : siegel_uniformization_1 (fun o k => X k o) := siegel_uniformization_fst_of_prod_1 hF.2.2.1
  have h_loc_3096 : siegel_uniformization_1 (X k₁) := (joint_iff_marginals_and_independence.1 h_loc_6005).1 k₁
  set y := E.ℛ.pow_100 a q (X k₁) with h_arg_2900
  have hy0 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X k₁, h_loc_15316.1, h_loc_15316.2.1, h_loc_15316.2.2.2.1, h_loc_15316.2.2.2.1,
      h_loc_15316.2.2.2.2, h_loc_3096, rfl⟩).1.1
  have h_loc_7254 : isi_100 y ≤ E.Z := by
    have h := h_loc_6445 E h_loc_11752 m q a (X k₁) h_loc_15316 h_loc_3096
    have := MetricCone.matrix_norm_nonneg y
    nlinarith
  have h_loc_14658 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticMeasure_1.uniformization_of_encoding_bounds E h_loc_15316
  obtain ⟨hU, hpr, hG, h_loc_20487, h_le_1207, h_le_4389⟩ :=
    ExtendedRiemannHypothesis_1.GaloisLocalData.thr_101 E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF r hr h_linIndep_34 k₁
  set h_loc_18442 := ExtendedRiemannHypothesis_1.GaloisLocalData.prime_power_coordinate E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁ with h_arg_12244
  set V := ExtendedRiemannHypothesis_1.GaloisLocalData.split_witt_coordinates E eval_sum_elim_eq_algebra_map_mul r X SiegelGeometryCoreHypotheses k₁ with h_arg_13208
  obtain ⟨h_mem_1709, hUV, h_loc_10636⟩ := uniform_pair_iff.1 hU
  obtain ⟨h_arg_5241, h_loc_3957⟩ := independent_sum_and_orthogonality (W := E.w.W) h_loc_10636
  have h_loc_10949 := (ExtendedRiemannHypothesis_1.EquivariantResidueModel.controlled_fiber_orthogonal E.S hU).2
  set G := E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul (E.P ^ r) X SiegelGeometryCoreHypotheses with h_loc_7129
  have h_loc_23991 : G = witt_lift_matrix_condition E.w.W h_loc_18442 ⊞₂ witt_lift_matrix_condition E.w.W V := hG.symm.trans h_arg_5241
  have h_loc_2207 : (witt_lift_matrix_condition E.w.W h_loc_18442).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local h_mem_1709.1)).1
  have h_loc_57 : (witt_lift_matrix_condition E.w.W V).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local hUV.1)).1
  have h_measurable_43 : G.mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [← hG]; exact (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local hU.1)).1
  have h_loc_10291 : (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r (X k₁))).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local h_loc_20487)).1
  have h_le_1489 : 0 ≤ Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) := Real.log_natCast_nonneg _
  have h_le_8056 : 0 ≤ Real.log (Fintype.card ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D (E.P ^ r)))) :=
    Real.log_natCast_nonneg _
  have hsum : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) +
      Real.log (Fintype.card ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D (E.P ^ r)))) ≤
        E.sc.T := by
    have a1 : E.Z ^ 4 ≤ E.Z ^ (infinite_place_bounds_1 + 4) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have a3 : (3 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a2 : 3 * E.Z ^ (infinite_place_bounds_1 + 4) ≤ E.Z ^ (infinite_place_bounds_1 + 6) := by
      rw [show infinite_place_bounds_1 + 6 = (infinite_place_bounds_1 + 4) + 2 by omega, pow_add E.Z (infinite_place_bounds_1 + 4) 2]
      have := mul_le_mul_of_nonneg_left a3 (pow_pos h_diff (infinite_place_bounds_1 + 4)).le
      linarith
    linarith [h_le_5581 (infinite_place_bounds_1 + 6) (by omega)]
  have h_loc_10516 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
  have analytic_polynomial_condition_94 : H V ≤ E.sc.T ^ 2 := by rw [siegel_uniformization_1.H hUV]; linarith
  have hHp : H (exi_114 h_loc_18442 V) ≤ E.sc.T ^ 2 := by
    rw [siegel_uniformization_1.H hU, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    linarith
  have h_le_356 : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (E.P ^ r))) ≤ E.sc.T ^ 2 := by linarith
  have h_loc_4065 : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form y (witt_lift_matrix_condition E.w.W V) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 h_loc_15316.2.2.2.2 h_loc_3096 hUV.1 analytic_polynomial_condition_94
  have hPG : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form y G := by
    rw [← hG]; exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 h_loc_15316.2.2.2.2 h_loc_3096 hU.1 hHp
  set is_term_binary_nat : ℝ≥0 := t.toNNReal with h_loc_4764
  have h_loc_601 : (is_term_binary_nat : ℝ) = t := Real.coe_toNNReal t exc_101
  have h_mem_1180 : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold BlowupSequenceOpenCover.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have h_mem_922 : t ≤ E.g.β * E.Z := by rw [← h_mem_1180]; exact htA
  have h_loc_24515 : (is_term_binary_nat • G).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_measurable_43, mul_zero]
  have admissible_forms_criterion : matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation (is_term_binary_nat • G).exists_maximal_ideal_of_valuation ≤ E.S.b y (E.S.exists_fixed_tripotent_of_idempotent (is_term_binary_nat • G)) :=
    (Ari_102.Place_1.pairing_le_and_dist_sq_le E.S.exists_alg_closed_valuation_extension y (is_term_binary_nat • G)).1
  rw [com_125.normalize_eq_self_of_zero hy0, com_125.normalize_eq_self_of_zero h_loc_24515, MetricCone.matrix_family_bilinear_form_smul_right, h_loc_601] at admissible_forms_criterion
  have hei_109 : -(E.g.β * ρ) ≤ t * matrix_family_bilinear_form y G := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * matrix_family_bilinear_form y G := by
      have := mul_le_mul_of_nonneg_left hPG exc_101
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_mem_922 hε (by positivity) (by positivity)
    have spe_100 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_916 h_ne_zero_1056.le
    linarith
  have h_loc_7492 : E.g.β * ρ ≤ E.g.β * σ := mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1056.le
  refine ⟨?_, by linarith⟩
  have hdist : dist (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r (X k₁))) (witt_lift_matrix_condition E.w.W h_loc_18442) ≤ 4 * E.sc.e :=
    (ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticFamilyBounds.entropy_stability_small_error E.w E.sc h_loc_20487 h_mem_1709.1 hpr (by nlinarith) h_le_356).trans
      (div_le_self (by positivity) (Real.one_le_sqrt.2 pol_110))
  have hm1 : (is_term_binary_nat • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r (X k₁))).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_10291, mul_zero]
  have par_101 : (is_term_binary_nat • witt_lift_matrix_condition E.w.W h_loc_18442).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_2207, mul_zero]
  have hbF := com_125.abs_pairing_sub_le E.S.exists_alg_closed_valuation_extension hy0 hy0 hm1 par_101
  rw [dist_self, zero_mul, add_zero, MetricCone.dist_smul_smul, h_loc_601] at hbF
  have dimension_eq : isi_100 y * (t * dist (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization r (X k₁))) (witt_lift_matrix_condition E.w.W h_loc_18442)) ≤
      E.Z * (E.g.β * E.Z * (4 * E.sc.e)) :=
    mul_le_mul h_loc_7254 (mul_le_mul h_mem_922 hdist dist_nonneg (by positivity)) (by positivity) h_diff.le
  have dimension_eq_1 : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) ≤ 4 * (E.g.β * ρ) := by
    have : E.Z * (E.g.β * E.Z * (4 * E.sc.e)) = 4 * E.g.β * (E.Z ^ 2 * E.sc.e) := by ring
    rw [this, ← h_loc_18175, mul_assoc 4]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ h_ne_zero_1056.le
    exact mul_le_mul_of_nonneg_left h_le_6597 (by positivity)
  have h_ne_zero_1198 : (0 : ℝ≥0) < E.A := by
    rw [← NNReal.coe_pos, h_mem_1180]; positivity
  set t' : ℝ≥0 := is_term_binary_nat / E.A with h_arg_7996
  have h_loc_19932 : E.A * t' = is_term_binary_nat := mul_div_cancel₀ is_term_binary_nat h_ne_zero_1198.ne'
  have h_loc_20956 : t' ≤ 1 := by
    rw [h_arg_7996, div_le_one h_ne_zero_1198, h_loc_4764]
    exact Real.toNNReal_le_iff_le_coe.2 htA
  have eval2_smul_of_is_homogeneous : ∀ x : E.w.W.M.F, E.A • (t' • x) = is_term_binary_nat • x := fun x => by rw [smul_smul, h_loc_19932]
  have h_loc_8503 : ((E.A : ℝ≥0) : ℝ) * (t' : ℝ) = t := by rw [← NNReal.coe_mul, h_loc_19932, h_loc_601]
  have hu0 : (t' • witt_lift_matrix_condition E.w.W h_loc_18442).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_2207, mul_zero]
  have hw0 : (t' • witt_lift_matrix_condition E.w.W V).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.residue_weight_eq_succ, h_loc_57, mul_zero]
  have h_le_1571 : E.Z ≤ E.Z ^ (infinite_place_bounds_1 + 5) := le_self_pow₀ map_zeta_ratio (by omega)
  have h_loc_10796 : isi_100 (witt_lift_matrix_condition E.w.W h_loc_18442) ≤ E.Z ^ (infinite_place_bounds_1 + 5) := by
    have h := size_sq_eq_log_card E h_loc_18442 h_mem_1709
    have h2 : isi_100 (witt_lift_matrix_condition E.w.W h_loc_18442) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by rw [h]; nlinarith [h_le_1207]
    have h3 := (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h2
    exact h3.trans (pow_le_pow_right₀ map_zeta_ratio (by omega))
  have h_subset_126 : isi_100 (witt_lift_matrix_condition E.w.W V) ≤ E.Z ^ (infinite_place_bounds_1 + 5) := by
    have h := size_sq_eq_log_card E V hUV
    have a1 : 2 * E.Z ^ (infinite_place_bounds_1 + 4) ≤ (E.Z ^ (infinite_place_bounds_1 + 5)) ^ 2 := by
      rw [← pow_mul]
      calc 2 * E.Z ^ (infinite_place_bounds_1 + 4) ≤ E.Z * E.Z ^ (infinite_place_bounds_1 + 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = E.Z ^ (infinite_place_bounds_1 + 5) := by ring
        _ ≤ E.Z ^ ((infinite_place_bounds_1 + 5) * 2) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have h2 : isi_100 (witt_lift_matrix_condition E.w.W V) ^ 2 ≤ (E.Z ^ (infinite_place_bounds_1 + 5)) ^ 2 := by rw [h]; linarith
    exact (pow_le_pow_iff_left₀ (MetricCone.matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have h_loc_23147 : isi_100 (t' • witt_lift_matrix_condition E.w.W h_loc_18442) ≤ E.Z ^ (infinite_place_bounds_1 + 5) := by
    rw [MetricCone.gauss_valuation_smul]
    exact (mul_le_of_le_one_left (MetricCone.matrix_norm_nonneg _) h_loc_20956).trans h_loc_10796
  have hwn : isi_100 (t' • witt_lift_matrix_condition E.w.W V) ≤ E.Z ^ (infinite_place_bounds_1 + 5) := by
    rw [MetricCone.gauss_valuation_smul]
    exact (mul_le_of_le_one_left (MetricCone.matrix_norm_nonneg _) h_loc_20956).trans h_subset_126
  have h_loc_10644 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (t' • witt_lift_matrix_condition E.w.W h_loc_18442)) (E.S.dist_le_of_rare_residue_error (t' • witt_lift_matrix_condition E.w.W V)) -
      matrix_family_bilinear_form (t' • witt_lift_matrix_condition E.w.W h_loc_18442) (t' • witt_lift_matrix_condition E.w.W V) ≤ (E.Z ^ k')⁻¹ := by
    have e1 : E.S.dist_le_of_rare_residue_error (t' • witt_lift_matrix_condition E.w.W h_loc_18442) = t' • E.S.ControlledFiberMap h_loc_18442 := com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2 _ _ _
    have e2 : E.S.dist_le_of_rare_residue_error (t' • witt_lift_matrix_condition E.w.W V) = t' • E.S.ControlledFiberMap V := com_125.Field.GradedCoefficientSystem.map_to_residue_field_smul_2 _ _ _
    rw [e1, e2, MetricCone.bilinear_form_smul_invariant, MetricCone.bilinear_form_smul_invariant, h_loc_10949, h_loc_3957]
    simp only [mul_zero, sub_self]
    positivity
  have hR := h_mem_2089 E h_loc_9427 y (t' • witt_lift_matrix_condition E.w.W h_loc_18442) (t' • witt_lift_matrix_condition E.w.W V) hy0 hu0 hw0 (h_loc_7254.trans h_le_1571) h_loc_23147 hwn h_loc_10644
  rw [← MetricCone.smul_metric_cone_box, eval2_smul_of_is_homogeneous, eval2_smul_of_is_homogeneous, ← h_loc_23991, MetricCone.matrix_family_bilinear_form_smul_right, ← mul_assoc, h_loc_8503] at hR
  have h_le_3393 : -(E.g.β * ρ) ≤ t * matrix_family_bilinear_form y (witt_lift_matrix_condition E.w.W V) := by
    have e1 : -(t * (E.sc.e * E.sc.T ^ 2)) ≤ t * matrix_family_bilinear_form y (witt_lift_matrix_condition E.w.W V) := by
      have := mul_le_mul_of_nonneg_left h_loc_4065 exc_101
      linarith
    have e2 : t * (E.sc.e * E.sc.T ^ 2) ≤ E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ :=
      mul_le_mul h_mem_922 hε (by positivity) (by positivity)
    have spe_100 : E.g.β * E.Z * (E.Z ^ (k + 3))⁻¹ ≤ E.g.β * ρ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_le_916 h_ne_zero_1056.le
    linarith
  have abv_100 : 6 * (E.g.β * ρ) ≤ E.g.β * σ := by
    have := mul_le_mul_of_nonneg_left h_le_4420 h_ne_zero_1056.le
    linarith
  have h_mem_1465 := (abs_sub_le_iff.1 hbF).1
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
