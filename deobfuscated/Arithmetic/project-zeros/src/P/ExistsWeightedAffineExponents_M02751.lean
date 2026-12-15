module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.ExistsAffineCoordinateExponent_M42756
public import P.ExistsUniformEncodingBounds_M40757
public import P.WeightBoundOfPointwiseLe_M11702
public import P.FrameReciprocalIdentity_M84813
public import P.WeightedMatrixConditionResidue_M40657
public import P.ResidueAlgebraMapMul_M37888
public import P.IndependentPairApproximation_M55734
public import P.BoundedParameterFinsetSum_M46242
public import P.PreservedUnderNonnegShift_M98724
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.FinitePolynomialSystemEstimate_M26091
public import P.BoundedParameterSetOfLoc_M68071
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem exists_weighted_affine_exponents : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (fun i => E.combine_residues_mod_target r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h_loc_6413⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_affine_relation_bounds (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := ArithmeticResidueCount.exists_affine_coordinate_exponent (L := L) κ
  obtain ⟨c₃, hN⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  obtain ⟨c₄, h_le_5388⟩ := NumberFieldIntegration_1.exists_uniform_encoding_bounds (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_mem_1440 h_le_8100 htop hU
  classical
  haveI := E.w.toExt.is_dense_of_hypotheses
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ map_zeta_ratio (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  set X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun i => E.combine_residues_mod_target r (D i) (H i) E.top
  set W : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun i => E.add_residue_representatives (D'' i) (X' i)
  set complex_valuation_condition : characteristic_locus → ∀ i, mem_of_coordinate_extension E.w.D (q i) := fun ω i => X' i ω
  set IsHypersurfacePresentation : characteristic_locus → ι → mem_of_coordinate_extension E.w.D (E.P ^ r) := fun ω i => D i ω
  set HeightAxioms : characteristic_locus → ι → mem_of_coordinate_extension E.w.D (E.slice_count r) := fun ω i => H i ω
  set DifferentialHeightData : characteristic_locus → ι → mem_of_coordinate_extension E.w.D E.top := fun ω i => W i ω
  set h_loc_2952 : characteristic_locus → ι → mem_of_coordinate_extension E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨polynomial_degree_condition_holds_11, h_le_2148, hVc, hres, hiv, h_mem_1333, h_loc_9541⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr h_le_8100 htop hU
  have h_mem_1629 : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 IsHypersurfacePresentation HeightAxioms)) := polynomial_degree_condition_holds_11
  have h_mem_1589 : siegel_uniformization_1 (exi_114 complex_valuation_condition DifferentialHeightData) := h_le_2148
  have hUc : siegel_uniformization_1 (exi_114 h_loc_2952 complex_valuation_condition) := hVc
  have hJX : E.coordinate_extension_condition X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (show siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω) (exi_114 IsHypersurfacePresentation HeightAxioms)) from hU)
  have h_loc_23437 : E.coordinate_extension_condition W := FiniteMeasureModels.uniformization_right h_mem_1589
  have h_loc_8499 : siegel_uniformization_1 complex_valuation_condition := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_mem_1629
  have h_loc_8322 : siegel_uniformization_1 (exi_114 IsHypersurfacePresentation HeightAxioms) := FiniteMeasureModels.uniformization_right h_mem_1629
  have h_loc_14607 : siegel_uniformization_1 IsHypersurfacePresentation := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8322
  have h_loc_16657 : siegel_uniformization_1 h_loc_2952 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hUc
  have h_loc_22176 : ∀ i, siegel_uniformization_1 (X' i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X')).1 h_loc_8499).1 i
  have h_integrable_60 : ∀ i, siegel_uniformization_1 (W i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := W)).1 h_loc_23437).1 i
  have h_loc_17437 : ∀ i, siegel_uniformization_1 (D'' i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := D'')).1 h_loc_16657).1 i
  have h_loc_18759 : ∀ i, E.EncodingSizeBounds m (c i) E.top := fun i =>
    h_le_5388 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have h_loc_1815 : ∀ _ : ι, E.RelativeDifferentialPointData m r E.top := fun i => by
    refine NumberFieldMeasure_10.relative_differential_point_data_of_bounds E hr ?_
    have h1 := (h_le_8100 i).1
    have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ h_le_468) (htop i)
    linarith
  have e₁ := h_loc_6413 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc h_loc_18759 h_mem_1440 h_le_8100 h_loc_1815 hJX h_loc_23437 hres
  have h_loc_14658 : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  have h_loc_6994 : Ari_102.PrimeLocalAnalysis.bou_100 complex_valuation_condition (E.residue_family_element b q X') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_loc_14658 (hb i)) (hb i).2.2.2.2 (h_loc_22176 i)).mono (fun o o' h => congrFun h i)
  have h_mem_1609 : mem_polar_cone_1 (E.residue_family_element b q X') := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (X' i) (h_loc_14658 (hb i)) (hb i).2.2.2.2 (h_loc_22176 i)
  have h_loc_15325 : Ari_102.PrimeLocalAnalysis.bou_100 DifferentialHeightData (E.residue_family_element c (fun _ => E.top) W) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_loc_14658 (h_loc_18759 i)) (h_loc_18759 i).2.2.2.2 (h_integrable_60 i)).mono (fun o o' h => congrFun h i)
  have hNB : mem_polar_cone_1 (E.residue_family_element c (fun _ => E.top) W) := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (W i) (h_loc_14658 (h_loc_18759 i)) (h_loc_18759 i).2.2.2.2 (h_integrable_60 i)
  have h_loc_9705 : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.combine_residues_mod_target r (D i) (H i) E.top o j = E.combine_residues_mod_target r (D i) (H i) E.top o' j
    simp only [BlowupSequenceOpenCover.combine_residues_mod_target]
    rw [ArithmeticVolume_5.frame_reciprocal_identity E r (D i) o j, ArithmeticVolume_5.frame_reciprocal_identity E r (D i) o' j, h1, h2]
  have h_loc_23658 : Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 IsHypersurfacePresentation HeightAxioms) (E.residue_family_element c (fun _ => E.top) D'') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_loc_14658 (h_loc_18759 i)) (h_loc_18759 i).2.2.2.2 (h_loc_17437 i)).mono (fun o o' h =>
        h_loc_9705 i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have h_loc_3921 : mem_polar_cone_1 (E.residue_family_element c (fun _ => E.top) D'') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
      E.ℛ.preserved_under_nonneg_shift (D'' i) (h_loc_14658 (h_loc_18759 i)) (h_loc_18759 i).2.2.2.2 (h_loc_17437 i)
  have h_loc_7832 : Ari_102.PrimeLocalAnalysis.Loc IsHypersurfacePresentation := h_loc_14607.1
  have h_finite_24 : Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 IsHypersurfacePresentation HeightAxioms) (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) :=
    (Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc h_loc_7832).mono (fun o o' h => congrArg Prod.fst h)
  have h_loc_834 : mem_polar_cone_1 (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) := (com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h := E.w.toMaskedCoefficientBounds) h_loc_7832).preserved_under_nonneg_shift
  have h_loc_14216 : Ari_102.PrimeLocalAnalysis.Loc complex_valuation_condition := h_loc_8499.1
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W complex_valuation_condition) := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_14216
  obtain ⟨u', hu', ho', h_arg_11230, h_arg_2851⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1629 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_3038, h_arg_11589, h_arg_3380⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1589 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_arg_11230 h_arg_2851 h_le_3038 h_arg_3380
  have hKA : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u' (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) :=
    ho'.weighted_matrix_condition_add_2 (h_arg_11230 _ h_loc_6994) (h_arg_2851 _ h_loc_834 h_finite_24)
  have h_loc_35 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u' (E.residue_family_element c (fun _ => E.top) D'') := h_arg_2851 _ h_loc_3921 h_loc_23658
  have h_le_6544 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u'' (E.residue_family_element c (fun _ => E.top) W) := h_arg_3380 _ hNB h_loc_15325
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have h_loc_20222 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_sum_family E.ℛ (a := c) (X := D'') (X' := W) (Z := complex_valuation_condition) hν (by omega)
    (fun i => h_loc_14658 (h_loc_18759 i)) (fun i => (h_loc_18759 i).2.2.2.2) (fun i => (h_loc_18759 i).2.2.2.2) hUc h_integrable_60
    (by rw [Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.H h_loc_8499]; exact h_mem_1333) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z i)) hiv
  have h_le_13 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_compatibility_2 E.S h_loc_6736 hu' hu'' ho' h_le_3038 hKA h_loc_35 h_le_6544 h_loc_20222
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep complex_valuation_condition IsHypersurfacePresentation :=
    (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 h_mem_1629).mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _)
      (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)
  have h_ne_zero_861 : matrix_family_bilinear_form (E.residue_family_element b q X') (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) = 0 := (bilinear_pair_of_indep h_loc_10636 h_loc_6994).2
  have hnA : isi_100 (E.residue_family_element b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb h_loc_22176
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.size_sq_eq_log_card E IsHypersurfacePresentation h_loc_14607]; exact h_loc_9541
  have hnα : isi_100 (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) ≤ E.Z ^ (κ + 3) := by
    have hsq := norm_add_sq_1 (E.residue_family_element b q X') (witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)
    rw [h_ne_zero_861] at hsq
    have h0 : 0 ≤ isi_100 (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) := dist_nonneg
    have h_lt_395 : 0 ≤ isi_100 (E.residue_family_element b q X') := dist_nonneg
    have hA2 : isi_100 (E.residue_family_element b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc isi_100 (E.residue_family_element b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h_lt_395 hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ map_zeta_ratio (by omega)
    have projection_eq_of_bracket_eq_zero : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.number_field_measure_eq]
    have hle : isi_100 (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have ite_101 := (abs_le.1 (pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) W)))).2
  rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value] at ite_101
  have hm1 : isi_100 (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) *
      dist (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := ArithmeticVolume_5.error_mul_scale_sq_le_inv_pow E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (by positivity)
  have par_101 : isi_100 (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ h_diff.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have h_loc_5685 : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.number_field_measure_eq])
    have matrix_comparison_of_local_data : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_diff k)
    have h_loc_116 : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 h_diff.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 matrix_comparison_of_local_data.le
    nlinarith
  have key : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) ≤
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X' ⊞₂ witt_lift_matrix_condition E.w.W IsHypersurfacePresentation)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7

end
