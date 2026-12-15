module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.BaseChangeBoundMono_M26611
public import P.WeightedMatrixConditionResidue_M40657
public import P.ZeroBoundedAndMemPolar_M79256
public import P.BoundedParameterFinsetSum_M46242
public import P.PreservedUnderNonnegShift_M98724
public import P.FinitePolynomialSystemEstimate_M26091
public import P.FlatConditionTranspose_M03472
public import P.BoundedParameterSetOfLoc_M68071
public import P.DisjointAverageNormDistBounds_M28661
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_coordinate_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : characteristic_locus → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) → (∀ i, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → siegel_uniformization_1 (fun ω => ((fun i => X i ω), V ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X ⊞₂ witt_lift_matrix_condition E.w.W V)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X ⊞₂ s • witt_lift_matrix_condition E.w.W V)) ≤
        ∑ i, galois_weight_bound_2 m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := uniform_coordinate_family_card_bound (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr h_arg_13489 _hs hb hc h_mem_1440 h_le_8100 htop hU
  classical
  set IntegralMatrixLift : characteristic_locus → ∀ i, mem_of_coordinate_extension E.w.D (q i) := fun o i => X i o with h_loc_4551
  set A := E.residue_family_element b q X with hA
  set C := E.residue_family_element c' q X with hC
  set F := witt_lift_matrix_condition E.w.W V with hF
  have blo_104 : E.coordinate_extension_condition X := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hU
  have h_loc_3471 := hmono E hE m r b c' q X hι hr hb hc h_mem_1440 h_le_8100 htop blo_104
  have h_loc_4065 := Ari_102.PrimeLocalAnalysis.ResidueLinearAlgebra.finite_group_coordinate_comparison hU
  have h_loc_10636 := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 hU
  have h_loc_4944 : Ari_102.PrimeLocalAnalysis.Loc V := (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hU).1
  have h_loc_15161 : ∀ i, siegel_uniformization_1 (X i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 blo_104).1 i
  have h_loc_14658 : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  have h_loc_6994 : Ari_102.PrimeLocalAnalysis.bou_100 IntegralMatrixLift A := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_loc_14658 (hb i)) (hb i).2.2.2.2 (h_loc_15161 i)).mono (fun o o' h => congrFun h i)
  have h_loc_1818 : Ari_102.PrimeLocalAnalysis.bou_100 IntegralMatrixLift C := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_loc_15161 i)).mono (fun o o' h => congrFun h i)
  have h_mem_1609 : mem_polar_cone_1 A := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (X i) (h_loc_14658 (hb i)) (hb i).2.2.2.2 (h_loc_15161 i)
  have h_loc_10562 : mem_polar_cone_1 C := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (X i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_loc_15161 i)
  have h_loc_4846 : Ari_102.PrimeLocalAnalysis.bou_100 V F := Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc h_loc_4944
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds F := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_4944
  have h_loc_20310 : mem_polar_cone_1 F := h_loc_6736.preserved_under_nonneg_shift
  have h_loc_11967 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (s • F) := h_loc_6736.smul s
  obtain ⟨u1, hu1, h_le_1058, h_arg_4321, h_arg_9635⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_4065 (1 : ℝ≥0)
  obtain ⟨mem_subfield_of_algebraic_sequence, hu2, h_loc_17390, h_arg_7802, h_arg_5583⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_4065 s
  simp only [one_smul] at h_le_1058 h_arg_4321 h_arg_9635
  have h_loc_13489 : Mri_100.weighted_witt_matrix_condition F u1 A := h_arg_9635 A h_mem_1609 h_loc_6994
  have h_loc_13241 : Mri_100.weighted_witt_matrix_condition F u1 C := h_arg_9635 C h_loc_10562 h_loc_1818
  have h_loc_3410 : Mri_100.weighted_witt_matrix_condition F u1 (s • F) := h_le_1058.weighted_matrix_condition_smul_2 h_le_1058.weighted_matrix_condition_self s
  have h_loc_12954 : Mri_100.weighted_witt_matrix_condition (s • F) mem_subfield_of_algebraic_sequence A := h_arg_5583 A h_mem_1609 h_loc_6994
  have h_loc_22721 : Mri_100.weighted_witt_matrix_condition (s • F) mem_subfield_of_algebraic_sequence C := h_arg_5583 C h_loc_10562 h_loc_1818
  have h_loc_6975 : Mri_100.weighted_witt_matrix_condition (s • F) mem_subfield_of_algebraic_sequence F := h_arg_7802 F h_loc_4846
  have h_loc_4386 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_6736 hu1 h_le_1058 h_loc_13489
  have h_loc_21367 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_6736 hu1 h_le_1058 h_loc_13241
  have h_loc_20568 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_6736 hu1 h_le_1058 h_loc_3410
  have h_loc_9636 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_11967 hu2 h_loc_17390 h_loc_12954
  have h_loc_14212 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_11967 hu2 h_loc_17390 h_loc_22721
  have h_loc_10880 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_11967 hu2 h_loc_17390 h_loc_6975
  have h_loc_15053 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.masked_pair_compatibility E.S h_loc_6736 hu1 h_le_1058
  have h_loc_2182 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.masked_pair_compatibility E.S h_loc_11967 hu2 h_loc_17390
  have hz : ∀ {Y : E.w.W.M.F}, Ari_102.PrimeLocalAnalysis.bou_100 IntegralMatrixLift Y → mem_polar_cone_1 Y → matrix_family_bilinear_form Y F = 0 := by
    intro Y hY h_loc_5409
    have h2 := com_125.Field.Quantitative_1.NumberFieldMeasure_1.independent_polar_cone_estimate E.w.toMaskedCoefficientBounds h_loc_10636 (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, h_loc_5409⟩ (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds IntegralMatrixLift)
      (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds V) ⟨h_loc_4846, h_loc_20310⟩
    simpa using h2
  have hH : isi_100 F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [Ari_102.PrimeLocalAnalysis.local_value_sq_eq h_loc_4944, Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.H (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right hU)]
  have isa_101 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error F) = 0 := by rw [h_loc_21367.2.1]; exact hz h_loc_1818 h_loc_10562
  have coordinate_transform : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error A) (E.S.dist_le_of_rare_residue_error (s • F)) = 0 := by
    rw [h_loc_9636.2.1, MetricCone.matrix_family_bilinear_form_smul_right, hz h_loc_6994 h_mem_1609, mul_zero]
  have continuous_dbar_norm_sq_sum : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [h_loc_10880.2.1, MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.pairing_self_eq_norm_sq, hH]
  have e1 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error C ⊞₂ E.S.dist_le_of_rare_residue_error (s • F)) =
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error C) + matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error (s • F)) :=
    h_loc_2182.pairing_box_add_of_opposite h_loc_14212.1 (h_loc_2182.weighted_matrix_condition_add_2 h_loc_9636.1 h_loc_10880.1)
  have e2 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) = matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A) + matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error F) :=
    h_loc_15053.pairing_box_add_of_opposite h_loc_4386.1 h_loc_21367.1
  have spe_100 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (s • F)) (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) =
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (s • F)) (E.S.dist_le_of_rare_residue_error A) + matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (s • F)) (E.S.dist_le_of_rare_residue_error F) :=
    h_loc_15053.pairing_box_add_of_opposite h_loc_4386.1 h_loc_20568.1
  rw [h_loc_4386.2.2, h_loc_14212.2.2, e1, MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error C), e2,
    MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error A ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error (s • F)), spe_100, MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error C) (E.S.dist_le_of_rare_residue_error A),
    MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error (s • F)) (E.S.dist_le_of_rare_residue_error A), MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error (s • F)) (E.S.dist_le_of_rare_residue_error F), isa_101, coordinate_transform, continuous_dbar_norm_sq_sum]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
