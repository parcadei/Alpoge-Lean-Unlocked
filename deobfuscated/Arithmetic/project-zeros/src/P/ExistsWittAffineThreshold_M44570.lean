module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.UniformizationOfEncodingBounds_M69489
public import P.EncodingSizeEstimate_M97240
public import P.ExistsWittFamilyBound_M75424
public import P.ResidueAlgebraMapMul_M37888
public import P.BoundedParameterFinsetSum_M46242
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinitePolynomialSystemEstimate_M26091
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_affine_threshold : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → galois_weight_type L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r))
      (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.EncodingSizeBounds m (b i) (q i)) → (∀ i, E.EncodingSizeBounds m (c i) (q i)) →
      (∀ i, E.RelativeDifferentialPointData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω))) (E.S.dist_le_of_rare_residue_error (E.residue_family_element c q X)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArithmeticDensity_2.exists_witt_extension_bound (L := L) κ (2 * k + 2 * κ + 4)
  obtain ⟨c₂, h₂⟩ := FieldCovolume.exists_witt_family_bound (L := L) κ (k + κ + 2)
  obtain ⟨c₃, h₃⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_le_8100 htop hU
  have e₁ := h₁ E (hE.mono (le_max_left _ _)) m r b q X D H hι hr hb h_le_8100 htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b q X D H hι hr hb h_le_8100 htop hU
  have blo_104 : siegel_uniformization_1 (fun ω (i : ι) => X i ω) :=
    (show siegel_uniformization_1 (exi_114 (fun ω (i : ι) => X i ω) (exi_114 (fun ω (i : ι) => D i ω) (fun ω (i : ι) => H i ω)))
      from hU).exists_level_three_translate
  have h_loc_15161 : ∀ i, siegel_uniformization_1 (X i) := fun i => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 blo_104).1 i
  have e₃ := h₃ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m c q X hι hc h_loc_15161
  have h_loc_14658 : ∀ {a : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m a qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  haveI := E.w.toExt.is_dense_of_hypotheses
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep (fun ω (i : ι) => X i ω) (fun ω (i : ι) => D i ω) :=
    (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 hU).mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl _)
      (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.observable_relation_prime_power_zero_one _ _)
  have hfy : Ari_102.PrimeLocalAnalysis.bou_100 (fun ω (i : ι) => X i ω) (E.residue_family_element b q X) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_loc_14658 (hb i)) (hb i).2.2.2.2 (h_loc_15161 i)).mono (fun o o' h => congrFun h i)
  have hfx : Ari_102.PrimeLocalAnalysis.bou_100 (fun ω (i : ι) => X i ω) (E.residue_family_element c q X) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun i _ =>
      (E.ℛ.fix (X i) (h_loc_14658 (hc i)) (hc i).2.2.2.2 (h_loc_15161 i)).mono (fun o o' h => congrFun h i)
  have hy0 : matrix_family_bilinear_form (E.residue_family_element b q X) (witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω)) = 0 := (bilinear_pair_of_indep h_loc_10636 hfy).2
  have hx0 : matrix_family_bilinear_form (E.residue_family_element c q X) (witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω)) = 0 := (bilinear_pair_of_indep h_loc_10636 hfx).2
  set y := E.residue_family_element b q X with h_arg_2900
  set x := E.residue_family_element c q X with h_arg_1444
  set F := witt_lift_matrix_condition E.w.W (fun ω (i : ι) => D i ω) with h_loc_13165
  have h_le_7972 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S y F
  have h_le_7863 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.bilinear_form_error_bound E.S F x
  rw [hy0] at h_le_7972
  rw [matrix_family_pairing_comm F x, hx0] at h_le_7863
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hZne : E.Z ≠ 0 := h_diff.ne'
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have intertwine_transformed_operator : (E.Z ^ (2 * k + 2 * κ + 4))⁻¹ = e ^ 2 := by
    rw [he, show 2 * k + 2 * κ + 4 = (k + κ + 2) * 2 by ring, pow_mul, inv_pow]
  rw [intertwine_transformed_operator] at e₁
  rw [← he] at e₂
  have hd : dist (E.S.dist_le_of_rare_residue_error (y ⊞₂ F)) (E.S.dist_le_of_rare_residue_error y ⊞₂ E.S.dist_le_of_rare_residue_error F) ≤ 2 * e := by
    have h0 : 0 ≤ dist (E.S.dist_le_of_rare_residue_error (y ⊞₂ F)) (E.S.dist_le_of_rare_residue_error y ⊞₂ E.S.dist_le_of_rare_residue_error F) := dist_nonneg
    nlinarith
  have hF0 : 0 ≤ matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error x) := by
    nlinarith [sq_nonneg (dist (E.S.dist_le_of_rare_residue_error (F ⊞₂ x)) (E.S.dist_le_of_rare_residue_error F ⊞₂ E.S.dist_le_of_rare_residue_error x))]
  have h_loc_20222 : dist (E.S.dist_le_of_rare_residue_error (y ⊞₂ F))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤ e :=
    (ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le E.S _ _).trans e₂
  have hw : isi_100 (E.S.dist_le_of_rare_residue_error x) ≤ E.Z ^ (κ + 1) := by rw [ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value]; exact e₃
  have hw0 : 0 ≤ isi_100 (E.S.dist_le_of_rare_residue_error x) := dist_nonneg
  have ist_101 := pairing_box_add_of_opposite (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y) (E.S.dist_le_of_rare_residue_error F)
  have ite_101 := (abs_le.1 (pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error y ⊞₂ E.S.dist_le_of_rare_residue_error F) (E.S.dist_le_of_rare_residue_error (y ⊞₂ F)))).2
  have ite_102 := (abs_le.1 (pairing_sub_profile_bound (E.S.dist_le_of_rare_residue_error x) (E.S.dist_le_of_rare_residue_error (y ⊞₂ F))
    (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)))).2
  rw [dist_comm] at ite_101
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error x), matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error x), matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error x)] at ist_101
  rw [matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error x), matrix_family_pairing_comm (E.S.dist_le_of_rare_residue_error x)] at ite_101 ite_102
  have hm1 : isi_100 (E.S.dist_le_of_rare_residue_error x) * dist (E.S.dist_le_of_rare_residue_error (y ⊞₂ F)) (E.S.dist_le_of_rare_residue_error y ⊞₂ E.S.dist_le_of_rare_residue_error F) ≤ E.Z ^ (κ + 1) * (2 * e) :=
    mul_le_mul hw hd dist_nonneg (by positivity)
  have par_101 : isi_100 (E.S.dist_le_of_rare_residue_error x) * dist (E.S.dist_le_of_rare_residue_error (y ⊞₂ F))
      (E.S.dist_le_of_rare_residue_error (E.residue_family_element b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ F)) ≤
      E.Z ^ (κ + 1) * e := mul_le_mul hw h_loc_20222 dist_nonneg (by positivity)
  have h_loc_22377 : E.Z ^ (κ + 1) * e = (E.Z ^ (k + 1))⁻¹ := by
    rw [he, show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add E.Z (κ + 1) (k + 1)]
    have : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZne
    field_simp
  have h_lt_1098 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_diff k)
  have h_loc_5685 : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h3 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  nlinarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7

end

