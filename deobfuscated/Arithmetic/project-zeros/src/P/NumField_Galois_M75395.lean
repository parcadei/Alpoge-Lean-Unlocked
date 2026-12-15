module

public import P.CoordinateAverage_M21289
public import P.GaloisFieldMeasureCondition_M09036
public import P.SiegelUniformizationEquiv_M22112
public import P.LiftChangeIndex_M20150
public import P.JointParameterComparison_M07352
public import P.UniformizationOfEncodingBounds_M69489
public import P.CoordinateExtensionFamilyBound_M95133
public import P.GaloisPowerSeriesBound_M56326
public import P.EncodingBoundsOfSmallRange_M23469
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.SiegelUniformizationCompEquiv_M13429
public import P.BoundedParameterSetOfLoc_M68071
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PolarConeSmulAdd_M19620
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ f : κ → BlowupSequenceOpenCover.PolynomialListBounds L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.conjugate_index_1 (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.RelativeDifferentialPointData m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      matrix_family_bilinear_form (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses) ≤ E.galois_weight_bound_3 κ q + (E.Z ^ k)⁻¹ := by
  intro infinite_place_bounds_1 k
  obtain ⟨k', c₁, h₁⟩ := BlowupSequenceOpenCover.coordinate_extension_family_bound_1 (L := L) infinite_place_bounds_1 k
  obtain ⟨c₂, h₂⟩ := BlowupSequenceOpenCover.galois_power_series_bound hH k'
  obtain ⟨c₃, h₃⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) infinite_place_bounds_1
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF f hf hd r N ht hr hS hq hN
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF).1
  obtain ⟨hm1, h_loc_17113, -, h_le_7038, -, -, h_arg_10161, -, h_loc_21404, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have coordinate_height_bound_one : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have lie_103 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨lie_103⟩
  set T : characteristic_locus → ι → mem_of_coordinate_extension E.w.D q' := fun o b => SiegelGeometryCoreHypotheses b o with h_arg_14208
  set T' : characteristic_locus → κ → mem_of_coordinate_extension E.w.D q := fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o with h_arg_6400
  set V : characteristic_locus → ι → mem_of_coordinate_extension E.w.D N := fun o b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o) with h_arg_13208
  have hUp : siegel_uniformization_1 (exi_114 T T') := hU
  have hUT : siegel_uniformization_1 T := siegel_uniformization_1.exists_level_three_translate hUp
  have hUT' : siegel_uniformization_1 T' := siegel_uniformization_1.snd hUp
  have h_mem_1589 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := fun b => siegel_uniformization_1.tendsto_of_flat_valuation_transfer hUT b
  have h_loc_11959 := GaloisNumberFields_2.coprime_prime_power_lift E SiegelGeometryCoreHypotheses hUT r N hq hN
  have hUV : siegel_uniformization_1 V := siegel_uniformization_1.snd h_loc_11959
  have h_mem_1980 : observable_relation V T := by
    intro ω ω' h
    funext b
    have hb : SiegelGeometryCoreHypotheses b ω = SiegelGeometryCoreHypotheses b ω' := congrFun h b
    simp only [h_arg_13208]
    change basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (SiegelGeometryCoreHypotheses b ω)) = basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (SiegelGeometryCoreHypotheses b ω'))
    rw [hb]
  set G : ι → BlowupSequenceOpenCover.PolynomialListBounds L := fun b => BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b with h_loc_7129
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, eva_108⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk h_le_515 => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm h_le_515) (e2.trans e1.symm) τ j eva_108
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have h_loc_9256 : ∀ b, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (G b)) q' := fun b => E.encoding_bounds_of_small_range (G b) (hG b) hm1 hmn h_loc_17113 h_loc_21404
  have h_loc_14658 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (E.exists_multiple_of_eigenvalue_mem (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (h_loc_9256 b).2.2.2.1⟩
  have h_loc_1352 : ∀ b, E.frame_vanishing_and_independence (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.exists_multiple_of_eigenvalue_mem (G b) := by
    intro b
    funext τ k μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h_loc_23210 : ∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (E.exists_multiple_of_eigenvalue_mem (G b)) := by
    intro b
    have h := h₂ E h_loc_11752 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 h_loc_17113 hmn hr (hG b)
      (by rw [h_loc_1352]; exact (h_loc_9256 b).2.2.2.1) (by rw [h_loc_1352]; intro _ _ _; exact le_rfl) (ht b)
    rwa [h_loc_1352] at h
  have h_loc_18129 : ∀ b, bou_100 T (E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (G b)) q' (SiegelGeometryCoreHypotheses b)) := by
    intro b g hg
    refine E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_loc_10436 : bou_100 T (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) := (box_cone_and_is_closed_of_bounded_parameters T).1.prime_power_fiber_scaling_finset_sum fun b _ => h_loc_18129 b
  have hle_103 := com_125.Field.Ext.polar_cone_smul_add E.w.toExt
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} := ⟨by
      have h0 := mem_polar_cone_of_local (W := E.w.W) (Loc.smooth_curve_pair_function hUT'.1 (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
      rwa [valuation_matrix_const] at h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_le_2894 : mem_polar_cone_1 (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) :=
    h_loc_798.prime_power_fiber_scaling_finset_sum fun b _ => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_loc_14658 b) h_loc_21404 (h_mem_1589 b)
  have h_ne_zero_1014 : bou_100 T' (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := bounded_parameter_set_of_loc hUT'.1
  have hAN : mem_polar_cone_1 (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := mem_polar_cone_of_local hUT'.1
  have h_mem_1680 : bou_100 T (witt_lift_matrix_condition E.w.W V) := bou_100.mono (bounded_parameter_set_of_loc hUV.1) h_mem_1980
  have h_le_7201 : mem_polar_cone_1 (witt_lift_matrix_condition E.w.W V) := mem_polar_cone_of_local hUV.1
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep V T' := (siegel_uniformization_1.alg_100 hUp).mono h_mem_1980 (fun _ _ h => h)
  have h_loc_20310 : E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W V ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses := (independent_sum_and_orthogonality (W := E.w.W) h_loc_10636).1
  have hsplit := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.joint_parameter_comparison E.w hUp h_loc_10436 h_mem_1680 h_ne_zero_1014 h_ne_zero_1014 h_le_2894 h_le_7201 hAN hAN
  have hnA : matrix_family_bilinear_form (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) = E.galois_weight_bound_3 κ q := by
    rw [pairing_self_eq_norm_sq, show E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W T' from rfl, BlowupSequenceOpenCover.size_sq_eq_log_card E T' hUT',
      BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_le_4389 : Real.log (Fintype.card (ι → mem_of_coordinate_extension E.w.D N)) ≤ E.Z ^ infinite_place_bounds_1 := by
    refine le_trans ?_ h_arg_10161
    rw [BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have h_loc_21562 : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero lie_103
    gcongr
  have h_subset_126 : isi_100 (witt_lift_matrix_condition E.w.W V) ≤ E.Z ^ infinite_place_bounds_1 := by
    have h2 := BlowupSequenceOpenCover.size_sq_eq_log_card E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ infinite_place_bounds_1 := one_le_pow₀ coordinate_height_bound_one
    have h0 := matrix_norm_nonneg (witt_lift_matrix_condition E.w.W V)
    nlinarith
  have h_loc_13816 : E.ultrafilter_bounded (witt_lift_matrix_condition E.w.W V) := by
    have h := h₃ E h_loc_13482 (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → mem_of_coordinate_extension E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ coordinate_height_bound_one)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => h_le_4389) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have h_loc_198 := h₁ E h_loc_9427 (ν := ι) m r (fun b => E.exists_multiple_of_eigenvalue_mem (G b)) (fun _ => q') SiegelGeometryCoreHypotheses (fun b => E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b)) V
    (witt_lift_matrix_condition E.w.W V) h_le_7038 h_loc_17113 hr h_loc_9256 h_loc_23210 (fun _ => hS) hUT h_loc_11959
    (fun b => by rw [ModularMeasure_3.measure_eq_zero_of_forall_not_1 (fun o h => h rfl)]; linarith [E.sc.tau_pos]) h_loc_13816 h_subset_126
    (bounded_parameter_set_of_loc hUV.1)
  have h_loc_10644 := E.S.res.pairing_le_residue_pairing (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) (witt_lift_matrix_condition E.w.W V)
  rw [h_loc_20310, hsplit.2, hnA]
  have : matrix_family_bilinear_form (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses) (witt_lift_matrix_condition E.w.W V) ≤ (E.Z ^ k)⁻¹ := h_loc_10644.trans h_loc_198
  linarith

end ExtendedRiemannHypothesis_1.GaloisMeasure

end
