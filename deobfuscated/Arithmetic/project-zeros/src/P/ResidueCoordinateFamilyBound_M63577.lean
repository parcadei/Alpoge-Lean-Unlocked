module
public import P.CombineCoordinateFamilies_M58192
public import P.CoordinateFamilyEstimate_M45391
public import P.ExistsAffineResidueThreshold_M58555
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.FrameReciprocalIdentity_M84813
public import P.WeightedMatrixConditionResidue_M40657
public import P.ResidueAlgebraMapMul_M37888
public import P.IndependentPairApproximation_M55734
public import P.BoundedParameterFinsetSum_M46242
public import P.PreservedUnderNonnegShift_M98724
public import P.PrimePowerLiftConditionReindex_M74183
public import P.BoundedParameterSetOfLoc_M68071
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasure_15

set_option maxHeartbeats 800000 in
theorem residue_coordinate_family_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → galois_weight_type L) (s : galois_weight_type L) (G : Matrix ι ι ℤ)
      (coordinate_field_condition_var h_loc_24982 : ι → ℕ) [∀ i, NeZero (coordinate_field_condition_var i)] [∀ i, NeZero (h_loc_24982 i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (h_loc_24982 i)) (H : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.EncodingSizeBounds m (a i) (coordinate_field_condition_var i)) → (∀ i, E.EncodingSizeBounds m s (h_loc_24982 i)) → (∀ i, E.EncodingSizeBounds m (c i) E.top) →
      (∀ i, E.P ^ r ∣ coordinate_field_condition_var i) → (∀ i, E.P ^ r ∣ h_loc_24982 i) → (∀ i, h_loc_24982 i * E.Υ ≤ coordinate_field_condition_var i) → (∀ i, coordinate_field_condition_var i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var (fun i => combine_coordinate_families (X i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D))
               (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (lift_coordinate_family E G (witt_matrix_coordinates E G r D H) (fun i => combine_coordinate_families (X i) (D i))))) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element a coordinate_field_condition_var (fun i => combine_coordinate_families (X i) (D i)) ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c (fun _ => E.top) (witt_matrix_coordinates E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := ArchimedeanMeasure_1.exists_affine_residue_threshold (L := L) κ
  obtain ⟨c₂, hN⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G coordinate_field_condition_var h_loc_24982 _ _ X D H hι hr hei_103 dif_105 ha hs hc h_loc_19477 h_loc_22298 hDX h_loc_10009 hU
  classical
  haveI := E.w.toExt.is_dense_of_hypotheses
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ map_zeta_ratio (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans h_le_2910).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i) := fun i => combine_coordinate_families (X i) (D i) with hX'
  set D'' : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top := witt_matrix_coordinates E G r D H with h_loc_10948
  set W : ι → characteristic_locus → mem_of_coordinate_extension E.w.D E.top := lift_coordinate_family E G D'' X' with hW
  set complex_valuation_condition : characteristic_locus → ∀ i, mem_of_coordinate_extension E.w.D (coordinate_field_condition_var i) := fun ω i => X' i ω
  set IsHypersurfacePresentation : characteristic_locus → ∀ i, mem_of_coordinate_extension E.w.D (h_loc_24982 i) := fun ω i => D i ω
  set HeightAxioms : characteristic_locus → ι → mem_of_coordinate_extension E.w.D (E.slice_count r) := fun ω i => H i ω
  set DifferentialHeightData : characteristic_locus → ι → mem_of_coordinate_extension E.w.D E.top := fun ω i => W i ω
  set h_loc_2952 : characteristic_locus → ι → mem_of_coordinate_extension E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, h_le_5598⟩ := coordinate_field_extension_bound E G r X D H h_loc_14692 h_loc_22298 dif_105 hU
  obtain ⟨hVc, hiv, h_mem_1333⟩ :=
    hV E (hE.mono (by omega)) r G coordinate_field_condition_var h_loc_24982 X D H hι hr hei_103 dif_105 h_loc_19477 h_loc_22298 hDX h_loc_10009 hU
  have h_mem_1629 : siegel_uniformization_1 (exi_114 complex_valuation_condition (exi_114 IsHypersurfacePresentation HeightAxioms)) := hM3
  have h_mem_1589 : siegel_uniformization_1 (exi_114 complex_valuation_condition DifferentialHeightData) := h_le_5598
  have hUc : siegel_uniformization_1 (exi_114 h_loc_2952 complex_valuation_condition) := hVc
  have h_loc_23437 : E.coordinate_extension_condition W := hM2
  have h_loc_8499 : siegel_uniformization_1 complex_valuation_condition := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_mem_1629
  have h_loc_8322 : siegel_uniformization_1 (exi_114 IsHypersurfacePresentation HeightAxioms) := FiniteMeasureModels.uniformization_right h_mem_1629
  have h_loc_14607 : siegel_uniformization_1 IsHypersurfacePresentation := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_8322
  have h_loc_16657 : siegel_uniformization_1 h_loc_2952 := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hUc
  have h_loc_22176 : ∀ i, siegel_uniformization_1 (X' i) := hM1
  have h_integrable_60 : ∀ i, siegel_uniformization_1 (W i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := W)).1 h_loc_23437).1 i
  have h_loc_20039 : ∀ i, siegel_uniformization_1 (D i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := D)).1 h_loc_14607).1 i
  have h_loc_17437 : ∀ i, siegel_uniformization_1 (D'' i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := D'')).1 h_loc_16657).1 i
  have h_loc_14658 : ∀ {b : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m b qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  have h_loc_6994 : Ari_102.PrimeLocalAnalysis.bou_100 complex_valuation_condition (E.residue_family_element a coordinate_field_condition_var X') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_loc_14658 (ha i)) (ha i).2.2.2.2 (h_loc_22176 i)).mono (fun o o' h => congrFun h i)
  have h_loc_19559 : Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 IsHypersurfacePresentation HeightAxioms) (E.residue_family_element (fun _ => s) h_loc_24982 D) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (h_loc_14658 (hs i)) (hs i).2.2.2.2 (h_loc_20039 i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have h_le_7064 : mem_polar_cone_1 (E.residue_family_element (fun _ => s) h_loc_24982 D) := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (D i) (h_loc_14658 (hs i)) (hs i).2.2.2.2 (h_loc_20039 i)
  have h_loc_15325 : Ari_102.PrimeLocalAnalysis.bou_100 DifferentialHeightData (E.residue_family_element c (fun _ => E.top) W) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_integrable_60 i)).mono (fun o o' h => congrFun h i)
  have hNB : mem_polar_cone_1 (E.residue_family_element c (fun _ => E.top) W) := com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (W i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_integrable_60 i)
  have h_loc_9705 : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.exists_residue_specialization r (D l) o = E.exists_residue_specialization r (D l) o' := fun l => by
      funext j
      rw [ArithmeticVolume_5.frame_reciprocal_identity, ArithmeticVolume_5.frame_reciprocal_identity, h1 l]
    show witt_matrix_coordinates E G r D H i o = witt_matrix_coordinates E G r D H i o'
    funext j
    simp only [witt_matrix_coordinates, BlowupSequenceOpenCover.matrix_prime_power_coordinates, hres, h2 i]
  have h_loc_23658 : Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 IsHypersurfacePresentation HeightAxioms) (E.residue_family_element c (fun _ => E.top) D'') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_loc_17437 i)).mono (fun o o' h =>
        h_loc_9705 i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have h_loc_3921 : mem_polar_cone_1 (E.residue_family_element c (fun _ => E.top) D'') :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun i _ =>
      E.ℛ.preserved_under_nonneg_shift (D'' i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_loc_17437 i)
  have h_loc_14216 : Ari_102.PrimeLocalAnalysis.Loc complex_valuation_condition := h_loc_8499.1
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W complex_valuation_condition) := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_14216
  obtain ⟨u', hu', ho', h_arg_11230, h_arg_2851⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1629 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_3038, h_arg_11589, h_arg_3380⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1589 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_arg_11230 h_arg_2851 h_le_3038 h_arg_3380
  have hKA : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u' (E.residue_family_element a coordinate_field_condition_var X' ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D) :=
    ho'.weighted_matrix_condition_add_2 (h_arg_11230 _ h_loc_6994) (h_arg_2851 _ h_le_7064 h_loc_19559)
  have h_loc_35 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u' (E.residue_family_element c (fun _ => E.top) D'') := h_arg_2851 _ h_loc_3921 h_loc_23658
  have h_le_6544 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W complex_valuation_condition) u'' (E.residue_family_element c (fun _ => E.top) W) := h_arg_3380 _ hNB h_loc_15325
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ map_zeta_ratio (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have h_loc_20222 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_sum_family E.ℛ (a := c) (X := D'') (X' := W) (Z := complex_valuation_condition) hν (by omega)
    (fun i => h_loc_14658 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc h_integrable_60
    (by rw [Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.H h_loc_8499]; exact h_mem_1333) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (z l)) hiv
  have h_le_13 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_compatibility_2 E.S h_loc_6736 hu' hu'' ho' h_le_3038 hKA h_loc_35 h_le_6544 h_loc_20222
  have hnA : isi_100 (E.residue_family_element a coordinate_field_condition_var X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a coordinate_field_condition_var X' hι ha h_loc_22176
  have hnS : isi_100 (E.residue_family_element (fun _ => s) h_loc_24982 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) h_loc_24982 D hι hs h_loc_20039
  have hnα : isi_100 (E.residue_family_element a coordinate_field_condition_var X' ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add _ _).trans (by linarith)
  have he := ArithmeticVolume_5.error_mul_scale_sq_le_inv_pow E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (by positivity)
  have hm : isi_100 (E.residue_family_element a coordinate_field_condition_var X' ⊞₂ E.residue_family_element (fun _ => s) h_loc_24982 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_diff k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_diff.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_diff.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.number_field_measure_eq]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_le_13, hm.trans hfin]

end NumberFieldMeasure_15

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
