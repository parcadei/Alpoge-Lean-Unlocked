module
public import P.CoordinateAverage_M21289
public import P.GaloisFieldMeasureCondition_M09036
public import P.LiftChangeIndex_M20150
public import P.UniformizationOfEncodingBounds_M69489
public import P.EncodingBoundsOfSmallRange_M23469
public import P.ProjectionEqZeroOfPolar_M85606
public import P.BoundedParameterSetAtZero_M21725
public import P.ConeSumLeAdd_M07095

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisExtension_6.GaloisConjugate

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem affine_chart_of_stalk_condition : ∀ infinite_place_bounds_1 : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (Θ : ι → galois_weight_type L) (s : ℝ≥0), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → PolynomialListBounds L, (∀ b τ j, BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b τ j ≤ m) →
      (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ (infinite_place_bounds_1 + 2) ∧
      (E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses ⊞₂ s • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      isi_100 (E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses ⊞₂ s • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ (infinite_place_bounds_1 + 2) := by
  intro infinite_place_bounds_1
  obtain ⟨cn, hn⟩ := exists_uniform_index_card_bound (L := L) infinite_place_bounds_1
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hs1 f h_loc_11788
  have hU := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF).1
  obtain ⟨hm1, h_loc_17113, -, h_le_7038, -, h_arg_1943, -, -, h_loc_21404, -, -, -⟩ := id hF
  have hUp : siegel_uniformization_1 (exi_114 (fun o b => SiegelGeometryCoreHypotheses b o) (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o)) := hU
  have hUT := siegel_uniformization_1.exists_level_three_translate hUp
  have hUT' := siegel_uniformization_1.snd hUp
  have h_mem_1589 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_loc_9215 : ∀ b, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) q' := fun b =>
    encoding_bounds_of_small_range (E := E) (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b) (h_loc_11788 b) hm1 hmn h_loc_17113 h_loc_21404
  have h_loc_17789 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_9215 b).2.2.2.1⟩
  have h_le_163 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  have hloc : Loc (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) := hUT'.1
  have h_mem_1609 : mem_polar_cone_1 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := mem_polar_cone_of_local hloc
  have hNB : mem_polar_cone_1 (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) :=
    com_125.Field.Quantitative_1.PlaceMass.polar_cone_of_bounded_parameters E.w Finset.univ _ fun b => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_loc_17789 b) h_loc_21404 (h_mem_1589 b)
  have h_loc_2619 : mem_polar_cone_1 (E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses) :=
    com_125.Field.Quantitative_1.PlaceMass.polar_cone_of_bounded_parameters E.w Finset.univ _ fun b => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_le_163 b) h_loc_21404 (h_mem_1589 b)
  have h_le_8298 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.projection_eq_zero_of_polar E.w.toExt h_mem_1609
  have h_le_1496 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.projection_eq_zero_of_polar E.w.toExt hNB
  have h_loc_10017 := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.projection_eq_zero_of_polar E.w.toExt h_loc_2619
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_lt_1098 : (1 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := one_le_pow₀ map_zeta_ratio
  have h_loc_11250 : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ^ 2 = E.galois_weight_bound_3 κ q := by
    rw [show E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) from rfl,
      size_sq_eq_log_card E _ hUT', BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_ne_zero_1014 : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ infinite_place_bounds_1 := by
    have h2 : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ^ 2 ≤ (E.Z ^ infinite_place_bounds_1) ^ 2 := by
      rw [h_loc_11250]; nlinarith
    nlinarith
  have h_le_46 : isi_100 (s • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ E.Z ^ infinite_place_bounds_1 := by
    rw [MetricCone.gauss_valuation_smul]
    have h0 : 0 ≤ isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := matrix_norm_nonneg _
    calc (s : ℝ) * isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ 1 * isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ infinite_place_bounds_1 := by rw [one_mul]; exact h_ne_zero_1014
  have hnB : isi_100 (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) ≤ E.Z ^ (infinite_place_bounds_1 + 1) :=
    hn E hE m (fun b => E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) (fun _ => q') SiegelGeometryCoreHypotheses h_le_7038 h_loc_9215 h_mem_1589
  have h_loc_1916 : isi_100 (E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses) ≤ E.Z ^ (infinite_place_bounds_1 + 1) :=
    hn E hE m Θ (fun _ => q') SiegelGeometryCoreHypotheses h_le_7038 (fun b => ⟨hm1, hmn, h_loc_17113, h_mem_1067 b, h_loc_21404⟩) h_mem_1589
  have hsum : E.Z ^ (infinite_place_bounds_1 + 1) + E.Z ^ infinite_place_bounds_1 ≤ E.Z ^ (infinite_place_bounds_1 + 2) := by
    have e : E.Z ^ (infinite_place_bounds_1 + 2) - (E.Z ^ (infinite_place_bounds_1 + 1) + E.Z ^ infinite_place_bounds_1) = E.Z ^ infinite_place_bounds_1 * (E.Z * (E.Z - 1) - 1) := by ring
    have h_loc_18083 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
    have : 0 ≤ E.Z ^ infinite_place_bounds_1 * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Mri_100.filtration_sum_projection, h_le_1496, h_le_8298, add_zero]
  · exact (com_125.FinitePrimeSets_1.cone_sum_le_add _ _).trans ((add_le_add hnB h_ne_zero_1014).trans hsum)
  · rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, h_loc_10017, h_le_8298, mul_zero, add_zero]
  · exact (com_125.FinitePrimeSets_1.cone_sum_le_add _ _).trans ((add_le_add h_loc_1916 h_le_46).trans hsum)

end ExtendedRiemannHypothesis_1.GaloisExtension_6.GaloisConjugate

end
