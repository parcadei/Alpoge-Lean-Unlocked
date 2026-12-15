module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ResidueSpecializationApply_M58901
public import P.SubgradientEstimateOfAntitone_M15734
public import P.WeightedMatrixConditionResidue_M40657
public import P.ZeroBoundedAndMemPolar_M79256
public import P.BoundedParameterSetFamily_M35002
public import P.PreservedUnderNonnegShift_M98724
public import P.FinitePolynomialSystemEstimate_M26091
public import P.FlatConditionTranspose_M03472
public import P.DisjointAverageNormDistBounds_M28661
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem affine_extension_complexity_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : galois_weight_type L) (b : ι → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e))
      (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.EncodingSizeBounds m s₀ (E.P ^ e) → E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₀ → E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (b z)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |matrix_family_bilinear_form (E.S.ControlledFiberMap X) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂
        E.residue_family_element b (fun _ => E.P ^ e) T)) - galois_weight_bound_2 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr twisted_real_part_cosine_bound _hs h_arg_2174 hf₀ _hf₁ hf₁ hfb _hr₀ h_arg_3907 h_arg_7909 h_arg_11189 h_arg_11030 hU
  classical
  have double_le_scaled_pow := FieldDensityBounds.witt_coordinate_extension_estimate_1 E r e X Y H T twisted_real_part_cosine_bound hU
  set W := E.add_residue_representatives (E.combine_residues_mod_target r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.pow_100 s₁ _ W with hA₁
  set A₀ := E.ℛ.pow_100 s₀ _ X with hA₀
  set A₂ := E.residue_family_element b (fun _ => E.P ^ e) T with hA₂
  set F := witt_lift_matrix_condition E.w.W X with hF
  have h_le_5808 : siegel_uniformization_1 X := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 double_le_scaled_pow
  have hVU := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right double_le_scaled_pow
  have hWU : siegel_uniformization_1 W := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun ω z => T z ω) hVU
  have hTU : siegel_uniformization_1 (fun ω z => T z ω) := Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right (E := W) hVU
  have hTi : ∀ z, siegel_uniformization_1 (T z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := T)).1 hTU).1 z
  have h_loc_14658 : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  have h_loc_11077 : Ari_102.PrimeLocalAnalysis.bou_100 X A₀ := E.ℛ.fix X (h_loc_14658 hf₀) hf₀.2.2.2.2 h_le_5808
  have hN₀ : mem_polar_cone_1 A₀ := E.ℛ.preserved_under_nonneg_shift X (h_loc_14658 hf₀) hf₀.2.2.2.2 h_le_5808
  have h_loc_10762 : Ari_102.PrimeLocalAnalysis.bou_100 (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (h_loc_14658 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : mem_polar_cone_1 A₁ := E.ℛ.preserved_under_nonneg_shift W (h_loc_14658 hf₁) hf₁.2.2.2.2 hWU
  have h_loc_1670 : Ari_102.PrimeLocalAnalysis.bou_100 (fun ω => (W ω, fun z => T z ω)) A₂ :=
    com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family E.w _ fun i _ =>
      (E.ℛ.fix (T i) (h_loc_14658 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : mem_polar_cone_1 A₂ := com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.polar_cone_of_bounded_parameters E.w _ fun i _ =>
    E.ℛ.preserved_under_nonneg_shift (T i) (h_loc_14658 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have h_loc_3155 : Ari_102.PrimeLocalAnalysis.Loc X := h_le_5808.1
  have h_loc_4846 : Ari_102.PrimeLocalAnalysis.bou_100 X F := Ari_102.PrimeLocalAnalysis.bounded_parameter_set_of_loc h_loc_3155
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds F := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_3155
  have h_loc_20310 : mem_polar_cone_1 F := h_loc_6736.preserved_under_nonneg_shift
  obtain ⟨u₁, hu₁, ho₁, h_loc_312, h_mem_1124⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) double_le_scaled_pow (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_loc_312 h_mem_1124
  have hK₀ : Mri_100.weighted_witt_matrix_condition F u₁ A₀ := h_loc_312 A₀ h_loc_11077
  have hK₁ : Mri_100.weighted_witt_matrix_condition F u₁ A₁ := h_mem_1124 A₁ hN₁ h_loc_10762
  have hK₂ : Mri_100.weighted_witt_matrix_condition F u₁ A₂ := h_mem_1124 A₂ hN₂ h_loc_1670
  have h_loc_7377 : Mri_100.weighted_witt_matrix_condition F u₁ (A₁ ⊞₂ A₀) := ho₁.weighted_matrix_condition_add_2 hK₁ hK₀
  have h_loc_2817 : Mri_100.weighted_witt_matrix_condition F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.weighted_matrix_condition_add_2 h_loc_7377 hK₂
  have R := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_condition_residue_1 E.S h_loc_6736 hu₁ ho₁ h_loc_2817
  have h_loc_10636 := (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 double_le_scaled_pow).symm
  have hz : ∀ {y : E.w.W.M.F}, Ari_102.PrimeLocalAnalysis.bou_100 (fun ω => (W ω, fun z => T z ω)) y → mem_polar_cone_1 y → matrix_family_bilinear_form y F = 0 := by
    intro y hy h_le_2894
    have h2 := com_125.Field.Quantitative_1.NumberFieldMeasure_1.independent_polar_cone_estimate E.w.toMaskedCoefficientBounds h_loc_10636 (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, h_le_2894⟩ (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds _) (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds X)
      ⟨h_loc_4846, h_loc_20310⟩
    simpa using h2
  have key : matrix_family_bilinear_form (E.S.ControlledFiberMap X) (E.S.dist_le_of_rare_residue_error (A₁ ⊞₂ A₀ ⊞₂ A₂)) = matrix_family_bilinear_form A₀ F := by
    change matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [MetricCone.matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error F), R.2.1, MetricCone.matrix_family_pairing_comm _ F, ho₁.pairing_add_of_complementary h_loc_7377 hK₂,
      ho₁.pairing_add_of_complementary hK₁ hK₀, MetricCone.matrix_family_pairing_comm F A₁, hz h_loc_10762 hN₁, MetricCone.matrix_family_pairing_comm F A₂, hz h_loc_1670 hN₂,
      MetricCone.matrix_family_pairing_comm F A₀]
    ring
  have hm := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.ArithmeticVolume_2.power_basis_pairing_error E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (h_loc_14658 hf₀) hf₀.2.2.2.2 h_le_5808
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ map_zeta_ratio (by omega : k + 2 ≠ 0)) hE.2.1
  have h_loc_18580 : 0 < E.sc.T := by linarith
  have ten_101 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.log_terms_le_fractional_powers.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) ten_101) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicMeasure_8

end
