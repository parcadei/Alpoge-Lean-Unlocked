module

public import P.PairedCoordinateValue_M45825
public import P.LiftChangeIndex_M20150
public import P.UniformizationOfEncodingBounds_M69489
public import P.ProjectionEqZeroOfPolar_M85606
public import P.EqZeroOfDerivationRelation_M34779
public import P.NormFinsetSumLe_M33164
public import P.ProjectionActionEqZeroOfLoc_M30268

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem affine_chart_of_stalk_condition : ∀ infinite_place_bounds_1 : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : galois_weight_type L) (k₁ : κ), E.EncodingSizeBounds m a q →
      (E.ℛ.pow_100 a q (X k₁)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (E.ℛ.pow_100 a q (X k₁)) ≤ E.Z ^ (infinite_place_bounds_1 + 2) ∧
      (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁)).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁)) ≤ E.Z ^ (infinite_place_bounds_1 + 2) ∧
      (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
          (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
              (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ (infinite_place_bounds_1 + 2) := by
  intro infinite_place_bounds_1
  obtain ⟨c1, h1⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA a k₁ h_loc_15316
  have h_mem_558 := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  obtain ⟨hm1, h_loc_17113, hU, hι, -, h_le_2500, -, h_le_5948, h_arg_13441, -, -, -⟩ := hF
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ pol_110) E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_ne_zero_861 : (0 : ℝ) < (E.A : ℝ) := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_diff.le)]
    exact mul_pos (by linarith) h_diff
  have hUX : siegel_uniformization_1 (fun o k => X k o) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o k => X k o) (E' := fun o b => SiegelGeometryCoreHypotheses b o) hU
  have h_loc_8872 : siegel_uniformization_1 (fun o b => SiegelGeometryCoreHypotheses b o) :=
    FiniteMeasureModels.uniformization_right (E := fun o k => X k o) (E' := fun o b => SiegelGeometryCoreHypotheses b o) hU
  have h_loc_3096 : siegel_uniformization_1 (X k₁) := (joint_iff_marginals_and_independence.mp hUX).1 k₁
  have h_le_6741 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := (joint_iff_marginals_and_independence.mp h_loc_8872).1
  have hme_110 : siegel_uniformization_1 (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) :=
    FiniteMeasureModels.uniformization_right (E := fun o b => SiegelGeometryCoreHypotheses b o) (E' := fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) h_mem_558.1
  have hn : m ≤ E.sc.n := h_loc_15316.2.1
  have h_le_4924 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm1, hn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have h_le_163 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  have h_loc_7287 : E.EncodingSizeBounds m (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q := ⟨hm1, hn, h_loc_17113, h_mem_1067 _, h_le_5948⟩
  have h_loc_22357 : ∀ {x : E.w.W.M.F}, mem_polar_cone_1 x → x.mul_volume_ball_le_lintegral_of_circle_average = 0 := fun hx =>
    ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.projection_eq_zero_of_polar E.w.toExt hx
  have h_loc_6445 : ∀ {a' : galois_weight_type L} {q₀ : ℕ} [NeZero q₀] {Y : characteristic_locus → mem_of_coordinate_extension E.w.D q₀}, E.EncodingSizeBounds m a' q₀ → siegel_uniformization_1 Y →
      isi_100 (E.ℛ.pow_100 a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, h_diff, Ari_102.MetricCone.matrix_norm_nonneg (E.ℛ.pow_100 a' q₀ Y)]
  have h_le_6929 : E.Z ≤ E.Z ^ (infinite_place_bounds_1 + 2) := le_self_pow₀ map_zeta_ratio (by omega)
  have mem_base_of_mem_dvr_localizations : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one h_ne_zero_861).2 hsA) zero_le_one
  have h_loc_22143 : (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 := com_125.projection_action_eq_zero_of_loc E.w.W hme_110.1
  have h_le_6024 : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ infinite_place_bounds_1 := by
    have h := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.size_sq_eq_log_card E (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) hme_110
    have hcard : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) = E.galois_weight_bound_3 κ q := by
      rw [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_bound_3]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ^ 2 ≤ E.Z ^ infinite_place_bounds_1 := by
      have e : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ^ 2 = E.galois_weight_bound_3 κ q := h.trans hcard
      rw [e]; exact h_le_2500
    have h_le_6517 : (1 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := one_le_pow₀ map_zeta_ratio
    nlinarith [h', Ari_102.MetricCone.matrix_norm_nonneg (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)]
  have dedekind_bound_of_eliminant : (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b))).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [com_125.Field.Quantitative_1.projection_weighted_sum_eq_zero (h := E.w.toMaskedCoefficientBounds)]
    exact Finset.sum_eq_zero fun b _ => h_loc_22357 (E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_le_163 b) h_arg_13441 (h_le_6741 b))
  have admissible_forms_criterion : isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc isi_100 (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁), isi_100 (E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) :=
          com_125.Field.Quantitative_1.GaloisSubgroups_1.norm_finset_sum_le_1 E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁), E.Z :=
          Finset.sum_le_sum fun b _ => h_loc_6445 ⟨hm1, hn, h_loc_17113, h_mem_1067 b, h_arg_13441⟩ (h_le_6741 b)
      _ = ((Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ h_diff.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨h_loc_22357 (E.ℛ.preserved_under_nonneg_shift (X k₁) h_le_4924 h_le_5948 h_loc_3096), (h_loc_6445 h_loc_15316 h_loc_3096).trans h_le_6929,
    h_loc_22357 (E.ℛ.preserved_under_nonneg_shift (X k₁) (h_le_163 _) h_le_5948 h_loc_3096), (h_loc_6445 h_loc_7287 h_loc_3096).trans h_le_6929, ?_, ?_⟩
  · rw [Ari_102.Mri_100.filtration_sum_projection, Ari_102.Mri_100.residue_weight_eq_succ, dedekind_bound_of_eliminant, h_loc_22143]
    simp
  · have eval2_smul_of_is_homogeneous : isi_100 ((s / (E.A : ℝ)).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ infinite_place_bounds_1 := by
      rw [Ari_102.MetricCone.gauss_valuation_smul]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ 1 * E.Z ^ infinite_place_bounds_1 :=
            mul_le_mul mem_base_of_mem_dvr_localizations h_le_6024 (Ari_102.MetricCone.matrix_norm_nonneg _) zero_le_one
        _ = E.Z ^ infinite_place_bounds_1 := one_mul _
    have h_loc_16003 : ∀ x y : E.w.W.M.F, isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
      intro x y
      have h := Ari_102.MetricCone.dist_translate_scaled_sum x y 0 0
      rw [Ari_102.MetricCone.box_zero_eq_top] at h
      exact h
    have h_loc_13196 : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.number_field_measure_eq]
    have ten_101 : E.Z ^ (infinite_place_bounds_1 + 2) = E.Z ^ infinite_place_bounds_1 * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := pow_nonneg h_diff.le _
    calc _ ≤ _ := h_loc_16003 _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ infinite_place_bounds_1 := add_le_add admissible_forms_criterion eval2_smul_of_is_homogeneous
      _ ≤ E.Z ^ infinite_place_bounds_1 * E.Z + E.Z ^ infinite_place_bounds_1 := by nlinarith [hι, h_diff]
      _ = E.Z ^ infinite_place_bounds_1 * (E.Z + 1) := by ring
      _ ≤ E.Z ^ infinite_place_bounds_1 * (E.Z * E.Z) := mul_le_mul_of_nonneg_left h_loc_13196 hP0
      _ = E.Z ^ (infinite_place_bounds_1 + 2) := ten_101.symm

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies

end
