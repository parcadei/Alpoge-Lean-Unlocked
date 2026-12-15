module
public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.LiftChangeIndex_M20150
public import P.UniformizationOfEncodingBounds_M69489
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.SiegelUniformizationCompEquiv_M13429
public import P.ProjectionEqZeroOfPolar_M85606

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisExtension_6

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem witt_root_coordinate_transfer (E : BlowupSequenceOpenCover L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q)
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (infinite_place_bounds_1 : ℕ) (hF : E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses) (Θ : ι → galois_weight_type L) (s : ℝ)
    (h_mem_1067 : ∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) (hs : 0 ≤ s) :
    matrix_family_bilinear_form (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses) = s * E.galois_weight_bound_3 κ q := by
  have hU := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF).1
  obtain ⟨hm1, h_loc_17113, -, -, -, -, -, -, h_loc_21404, -, -, -⟩ := hF
  set T : characteristic_locus → ι → mem_of_coordinate_extension E.w.D q' := fun o b => SiegelGeometryCoreHypotheses b o with h_arg_14208
  set T' : characteristic_locus → κ → mem_of_coordinate_extension E.w.D q := fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o with h_arg_6400
  have hUp : siegel_uniformization_1 (exi_114 T T') := hU
  have hUT : siegel_uniformization_1 T := siegel_uniformization_1.exists_level_three_translate hUp
  have hUT' : siegel_uniformization_1 T' := siegel_uniformization_1.snd hUp
  have h_mem_1589 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_loc_14658 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  have h_loc_18129 : ∀ b, bou_100 T (E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) := by
    intro b g hg
    refine E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_loc_923 : bou_100 T (prime_power_fiber_scaling_finset_sum Finset.univ fun b => E.A • E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) :=
    (box_cone_and_is_closed_of_bounded_parameters T).1.prime_power_fiber_scaling_finset_sum fun b _ => (box_cone_and_is_closed_of_bounded_parameters T).1.smul _ _ (h_loc_18129 b)
  have hloc : Loc T' := hUT'.1
  have h_ne_zero_1014 : bou_100 T' (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := bounded_parameter_set_of_loc hloc
  have hN : mem_polar_cone_1 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := mem_polar_cone_of_local hloc
  haveI := E.w.toExt.is_dense_of_hypotheses
  have h0 : matrix_family_bilinear_form (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (prime_power_fiber_scaling_finset_sum Finset.univ fun b => E.A • E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) = 0 :=
    bilinear_form_eq_zero_of_indep (siegel_uniformization_1.alg_100 hUp).symm hN h_ne_zero_1014 h_loc_923
  have hn : isi_100 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ^ 2 = E.galois_weight_bound_3 κ q := by
    rw [show E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W T' from rfl, size_sq_eq_log_card E T' hUT', galois_weight_bound_3, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses =
      s.toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ (fun b => E.A • E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) := by
    rw [coordinate_correlation, binary_sum_comm]
  rw [hu, Ari_102.PrimeLocalAnalysis.FiniteAverages.pairing_smul_add, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem eventually_plane_integral_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → PolynomialListBounds L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.galois_weight_bound_3 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.S.exists_fixed_tripotent_of_idempotent (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)) := by

  intro infinite_place_bounds_1 k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.exists_alg_closed_valuation_extension.pairing_le_and_dist_sq_le (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)).1
  have hloc : Loc (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) :=
    (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF).1.1.comp Prod.snd
  have hN : mem_polar_cone_1 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := mem_polar_cone_of_local hloc
  have hm := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.projection_eq_zero_of_polar E.w.toExt hN
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  rw [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.PlaceFamily.AdelicMeasure_7.GaloisAverages.pairing_lift_eq E.w.toExt hm,
    witt_root_coordinate_transfer E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF Θ s h_mem_1067 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end ExtendedRiemannHypothesis_1.GaloisExtension_6

end
