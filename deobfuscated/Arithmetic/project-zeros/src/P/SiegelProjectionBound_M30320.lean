module

public import P.BoundedParameterSetOfLoc_M68071
public import P.DisjointAverageNormDistBounds_M28661
public import P.FlatUltrafilterModel_M04735
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.DistLeOfObservableFamilyClose_M80661
public import P.FinsetSumCharacterCongr_M81169
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.PrimePowerLiftConditionReindex_M74183
public import P.MatrixFamilyPairingComm_M10674
public import P.FiltrationSumProjection_M65838
public import P.BinarySumComm_M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

variable (A : DenseRationalPlaceSystem) {Γ Θ G : Type} [Fintype Γ] [Fintype Θ] [Fintype G] [AddCommGroup G]

theorem siegel_projection_bound {B' : characteristic_locus → Γ} {Z : characteristic_locus → Θ} {D : characteristic_locus → G}
    (hU : siegel_uniformization_1 fun ω => (B' ω, Z ω, D ω)) (ι : Γ → G) {a a₂ : A.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (period_pairing_add_left_1 : bou_100 (exi_114 B' Z) a) (ha₂ : a₂.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (h_loc_6077 : bou_100 (exi_114 (fun ω => D ω + ι (B' ω)) Z) a₂) {e o : ℝ}
    (hd : dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤ e)
    (hip : matrix_family_bilinear_form a (witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤ o) :
    dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
        (filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => D ω + ι (B' ω))) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'))
        (filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (fun ω => D ω + ι (B' ω)))) ≤
        e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) ∧
      dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤
        2 * (e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B'))) := by
  classical
  set differential_field_condition_11 : characteristic_locus → G := fun ω => D ω + ι (B' ω) with submodule_independence
  have dedekind_valuation : siegel_uniformization_1 (exi_114 (exi_114 B' Z) D) := siegel_uniformization_comp_equiv hU (Equiv.prodAssoc Γ Θ G).symm
  let e2 : Γ × Θ × G ≃ Γ × G × Θ :=
    { toFun := fun q => (q.1, q.2.2 + ι q.1, q.2.1)
      invFun := fun q => (q.1, q.2.2, q.2.1 - ι q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have double_le_scaled_pow : siegel_uniformization_1 (exi_114 B' (exi_114 differential_field_condition_11 Z)) := siegel_uniformization_comp_equiv hU e2
  have hI1 : Indep (exi_114 B' Z) D := (uniform_pair_iff.1 dedekind_valuation).2.2
  have hI2 : Indep B' (exi_114 differential_field_condition_11 Z) := (uniform_pair_iff.1 double_le_scaled_pow).2.2
  have h_loc_23303 : Indep B' Z := hI2.mono (random_variable_relation_refl _) (coordinate_pair_relation _ _)
  have h_loc_4979 : Indep B' differential_field_condition_11 := hI2.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)
  have h_loc_7135 : Indep B' D := hI1.mono (observable_relation_prime_power_zero_one _ _) (random_variable_relation_refl _)
  have h_loc_12512 : Loc B' := h_loc_23303.1
  have h_le_986 : Loc D := h_loc_7135.2.1
  have h_loc_8025 : Loc differential_field_condition_11 := h_loc_4979.2.1
  have h_loc_711 : siegel_uniformization_1 (exi_114 B' D) :=
    uniform_pair_iff.2 ⟨siegel_uniformization_fst_of_prod_1 (uniform_pair_iff.1 dedekind_valuation).1, (uniform_pair_iff.1 dedekind_valuation).2.1, h_loc_7135⟩
  have h_loc_10312 : Loc (exi_114 B' D) := h_loc_711.1
  have hf1 : observable_relation (exi_114 B' D) (exi_114 differential_field_condition_11 B') := by
    intro ω ω' h
    simp only [submodule_independence, exi_114, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact ⟨h2, add_right_cancel h1⟩
  have hf2 : observable_relation (exi_114 differential_field_condition_11 B') (exi_114 B' D) := by
    intro ω ω' h
    simp only [submodule_independence, exi_114, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [h1, h2], h1⟩
  have power_bounds_of_rank_le : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := mem_polar_cone_of_local h_loc_12512
  have degree_expression_le_exp : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction D) := mem_polar_cone_of_local h_le_986
  have power_growth_estimate_of_le_pow : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := mem_polar_cone_of_local h_loc_8025
  have spec_sup_to_inverse : bou_100 B' (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := bounded_parameter_set_of_loc h_loc_12512
  have specialize_bivariate_coeffs_2 : bou_100 D (witt_lift_matrix_condition A.toNormalizedMeasureAction D) := bounded_parameter_set_of_loc h_le_986
  have f2 : bou_100 differential_field_condition_11 (witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := bounded_parameter_set_of_loc h_loc_8025
  have h_loc_19925 : bou_100 (exi_114 B' Z) (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := spec_sup_to_inverse.mono (observable_relation_prime_power_zero_one _ _)
  have h_loc_5871 : bou_100 (exi_114 differential_field_condition_11 Z) (witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := f2.mono (observable_relation_prime_power_zero_one _ _)
  have nonarchimedean_sum_le_one_mul : mem_polar_cone_1 a := mem_polar_cone_of_action_eq_zero ha
  have h_loc_19414 : mem_polar_cone_1 a₂ := mem_polar_cone_of_action_eq_zero ha₂
  have mem_succ_of_bounded_iteration : mem_polar_cone_1 (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, ha, power_bounds_of_rank_le.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_9871 : mem_polar_cone_1 (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, ha₂, power_growth_estimate_of_le_pow.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have fx : bou_100 (exi_114 B' Z) (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') := ModularMeasure_3.exists_uniform_witt_bound_1 period_pairing_add_left_1 h_loc_19925
  have h_loc_1345 : bou_100 (exi_114 differential_field_condition_11 Z) (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := ModularMeasure_3.exists_uniform_witt_bound_1 h_loc_6077 h_loc_5871
  have hu1 : (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B' =
      (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D := by
    have := (polar_cone_of_indep hI1 nonarchimedean_sum_le_one_mul power_bounds_of_rank_le mem_succ_of_bounded_iteration period_pairing_add_left_1 h_loc_19925 specialize_bivariate_coeffs_2 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero D)).2.2
    simpa only [box_zero_eq_top] using this
  obtain ⟨h_loc_15404, h_arg_14785⟩ := independent_sum_and_orthogonality (W := A.toNormalizedMeasureAction) h_loc_7135
  have h_loc_24020 : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D) = witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11 ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B' := by
    rw [valuation_matrix_eq_of_same_fibers hf1 hf2]; exact (independent_sum_and_orthogonality h_loc_4979.symm).1
  have polynomial_span_condition_holds : a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D) =
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B' := by
    have := (polar_cone_of_indep hI2.symm h_loc_19414 power_growth_estimate_of_le_pow h_loc_9871 h_loc_6077 h_loc_5871 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero B') spec_sup_to_inverse).2.2
    rw [h_loc_24020]; simpa only [box_zero_eq_top, zero_box_add_1] using this
  have h_loc_20135 : matrix_family_bilinear_form (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B') = matrix_family_bilinear_form a (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := by
    rw [binary_sum_comm]; exact PrimeAverages.pairing_add_of_indep hI1.symm degree_expression_le_exp specialize_bivariate_coeffs_2 period_pairing_add_left_1 h_loc_19925
  have h_loc_19530 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction B') a₂ = 0 := by
    have := PrimeAverages.pairing_add_of_indep hI2 power_bounds_of_rank_le spec_sup_to_inverse (ProjectiveKobayashiChain.bounded_parameter_set_at_zero (exi_114 differential_field_condition_11 Z)) h_loc_6077
    simpa only [box_zero_eq_top, bilinear_form_zero_left] using this
  have h_le_6614 : 0 ≤ isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction B') := dist_nonneg
  have hnB : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction B') = Real.sqrt (H B') := by
    rw [← local_value_sq_eq (W := A.toNormalizedMeasureAction) h_loc_12512, Real.sqrt_sq h_le_6614]
  have hnp : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) ^ 2 = H B' + H D := by
    rw [h_loc_15404, norm_add_sq_1, local_value_sq_eq h_loc_12512, local_value_sq_eq h_le_986, h_arg_14785]; ring
  have h_loc_15581 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) = H D := by
    rw [matrix_family_pairing_comm]; exact pairing_eq_entropy_of_observable h_loc_10312 (coordinate_pair_relation _ _)
  have h_loc_13386 : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) = H B' := by
    rw [matrix_family_pairing_comm]; exact pairing_eq_entropy_of_observable h_loc_10312 (observable_relation_prime_power_zero_one _ _)
  have hd' : dist (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤ e := by rw [dist_comm]; exact hd
  have hlip : matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction B') (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ≤
      matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction B') (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) + Real.sqrt (H B') * e := by
    have h3 := (abs_le.1 (pairing_sub_profile_bound (witt_lift_matrix_condition A.toNormalizedMeasureAction B') (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D))).2
    have h4 := mul_le_mul_of_nonneg_left hd' h_le_6614
    rw [hnB] at h3 h4
    linarith
  have hk : dist ((a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) ^ 2 ≤ 2 * o + 2 * e * Real.sqrt (H B') := by
    have e1 := dist_sq_eq_symm_integral ((a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have e2 := norm_add_sq_1 (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have spe_100 := norm_add_sq_1 a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction D)
    have finite_prime_condition_of_max_valuation_diff := norm_add_sq_1 a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have eval_zero_combination_eq_sq := local_value_sq_eq (W := A.toNormalizedMeasureAction) h_le_986
    have h_loc_14860 := local_value_sq_eq (W := A.toNormalizedMeasureAction) h_loc_12512
    have ist_101 := pairing_box_add_of_opposite (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have ite_101 := pairing_box_add_of_opposite (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction D)
    have ite_102 := pairing_box_add_of_opposite (witt_lift_matrix_condition A.toNormalizedMeasureAction D) a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have fou_104 := pairing_box_add_of_opposite (witt_lift_matrix_condition A.toNormalizedMeasureAction B') a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have iterate_five_apply := Ari_102.MetricCone.ContinuousWeights.pairing_add_self a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have c1 := matrix_family_pairing_comm ((a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    have c2 := matrix_family_pairing_comm (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) a₂
    have curve_point_vanishing_of_fiber_hypotheses := matrix_family_pairing_comm (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) (witt_lift_matrix_condition A.toNormalizedMeasureAction D)
    have integer_ring_criterion_of_saturation := matrix_family_pairing_comm (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have curve_point_bound_of_auxiliary_bounds := matrix_family_pairing_comm (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have valuation_extension_of_approximation := matrix_family_pairing_comm (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have polynomial_reduction_of_finite_count := matrix_family_pairing_comm a₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction D)
    nlinarith
  have has_deriv_at_linear_mul_difference : dist ((a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) ≤ Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt hk)
  have exists_normalized_moment_derivative : dist ((a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      ((a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤ e := by
    have := dist_translate_scaled_sum (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B') (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    rw [dist_self, add_zero] at this
    exact this.trans hd
  have huv : dist ((a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) ≤ e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [← hu1]; exact (dist_triangle _ _ _).trans (add_le_add exists_normalized_moment_derivative has_deriv_at_linear_mul_difference)
  have hP1 : filtration_level_condition_bounded_filtration_map (exi_114 B' Z) ((a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D) =
      a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B' := by
    rw [binary_sum_comm, filtration_add_independent hI1.symm (random_variable_relation_refl _) degree_expression_le_exp specialize_bivariate_coeffs_2 fx, ModularMeasure_3.bounded_map_eq fx]
  have hP2 : filtration_level_condition_bounded_filtration_map (exi_114 B' Z) (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D)) =
      witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := by
    rw [polynomial_span_condition_holds, binary_sum_comm, filtration_map_independent_sum hI2 (coordinate_pair_relation _ _) power_bounds_of_rank_le spec_sup_to_inverse h_loc_1345]
  have g1 : dist (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ModularMeasure_3.dist_filtration_map_le_1 (exi_114 B' Z) ((a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction D)
      (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' D))
    rw [hP1, hP2] at this
    exact this.trans huv
  have h_loc_3697 : filtration_level_condition_bounded_filtration_map Z (witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11)) =
      filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11) := by
    rw [filtration_add_independent h_loc_23303 (random_variable_relation_refl Z) power_bounds_of_rank_le spec_sup_to_inverse (ModularMeasure_3.bounded_filtration_map_mem Z _),
      ModularMeasure_3.bounded_map_eq (ModularMeasure_3.bounded_filtration_map_mem Z _)]
  have g2 : dist (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')) (filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11)) ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    have := ModularMeasure_3.dist_filtration_map_le_1 Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11))
    rw [h_loc_3697] at this
    exact this.trans g1
  rw [binary_sum_comm (filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11)) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')]
  refine ⟨g1, g2, ?_⟩
  have h5 : dist (witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11))
      (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤
      e + Real.sqrt (2 * o + 2 * e * Real.sqrt (H B')) := by
    rw [binary_sum_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction B')]
    have := dist_translate_scaled_sum (filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11)) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
      (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')) (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact g2)
  have abv_100 := dist_triangle (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    (witt_lift_matrix_condition A.toNormalizedMeasureAction B' ⊞₂ filtration_level_condition_bounded_filtration_map Z (a₂ ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction differential_field_condition_11))
    (filtration_level_condition_bounded_filtration_map Z (a ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
  linarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
