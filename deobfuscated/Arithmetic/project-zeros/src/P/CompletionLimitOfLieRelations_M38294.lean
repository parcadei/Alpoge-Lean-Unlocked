module
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.NumField_Measure_M01237
public import P.UniformizationOfEncodingBounds_M69489
public import P.PadicCoefficientPi_M81318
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
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticModulus
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem completion_limit_of_lie_relations : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : galois_weight_type L) (a b : ν → galois_weight_type L)
      (X : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 2)) (V : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.EncodingSizeBounds m a₁ (E.P ^ e * E.Υ ^ 2) → E.EncodingSizeBounds m a₀ (E.P ^ e * E.Υ ^ 4) → E.EncodingSizeBounds m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.EncodingSizeBounds m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.EncodingSizeBounds m (a z) (E.P ^ e)) → (∀ z, E.EncodingSizeBounds m (b z) (E.P ^ e)) →
      E.RelativeDifferentialPointData m r (E.P ^ e) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 2) → E.RelativeDifferentialPointData m r (E.P ^ e * E.Υ ^ 4) →
      siegel_uniformization_1 (fun ω => (X ω, V ω, fun z => T z ω)) →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ V ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T))
               (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) ≤
        matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ V ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T))
          (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s₁ _ V ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) κ
  obtain ⟨c₂, hR⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  obtain ⟨c₃, hW⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.joint_residue_probability_bound (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr twisted_real_part_cosine_bound ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 integral_polynomial_data_1 hU
  classical
  haveI := E.w.toExt.is_dense_of_hypotheses
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ map_zeta_ratio (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.nat_matrix_to_real := hE.1
  have h_loc_14658 : ∀ {p : galois_weight_type L} {qq : ℕ}, E.EncodingSizeBounds m p qq → SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, hf.2.2.2.1⟩
  set reindexed_coordinate_locus : characteristic_locus → ν → mem_of_coordinate_extension E.w.D (E.P ^ e) := fun ω z => T z ω with h_loc_10696
  have h_mem_1629 : siegel_uniformization_1 (exi_114 X (exi_114 V reindexed_coordinate_locus)) := hU
  have h_mem_1589 : siegel_uniformization_1 (exi_114 X (exi_114 (E.add_residue_representatives V X) reindexed_coordinate_locus)) := FiniteMeasureModels.siegel_uniformization_comp_equiv hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_loc_20584 : siegel_uniformization_1 X := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_mem_1629
  have h_loc_11735 : siegel_uniformization_1 (exi_114 V reindexed_coordinate_locus) := FiniteMeasureModels.uniformization_right h_mem_1629
  have h_loc_10340 : siegel_uniformization_1 V := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_11735
  have h_loc_4142 : siegel_uniformization_1 reindexed_coordinate_locus := FiniteMeasureModels.uniformization_right h_loc_11735
  have hTi : ∀ z, siegel_uniformization_1 (T z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := T)).1 h_loc_4142).1 z
  have h_loc_1572 : siegel_uniformization_1 (exi_114 (E.add_residue_representatives V X) reindexed_coordinate_locus) := FiniteMeasureModels.uniformization_right h_mem_1589
  have h_loc_7481 : siegel_uniformization_1 (E.add_residue_representatives V X) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_1572
  have h_loc_2253 : siegel_uniformization_1 (exi_114 X V) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := exi_114 X V) (E' := reindexed_coordinate_locus) (FiniteMeasureModels.siegel_uniformization_comp_equiv hU (Equiv.prodAssoc _ _ _).symm)
  have h_le_6203 : siegel_uniformization_1 (exi_114 V X) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_2253 (Equiv.prodComm _ _)
  have variable_mem_family : ∀ {p : galois_weight_type L}, E.EncodingSizeBounds m p (E.P ^ e * E.Υ ^ 2) → Ari_102.PrimeLocalAnalysis.bou_100 X (E.ℛ.pow_100 p _ X) :=
    fun hf => E.ℛ.fix X (h_loc_14658 hf) hf.2.2.2.2 h_loc_20584
  have definable_iterate_growth_bounds : ∀ {p : galois_weight_type L}, E.EncodingSizeBounds m p (E.P ^ e * E.Υ ^ 4) → Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 V reindexed_coordinate_locus) (E.ℛ.pow_100 p _ V) :=
    fun hf => (E.ℛ.fix V (h_loc_14658 hf) hf.2.2.2.2 h_loc_10340).mono (fun o o' h => congrArg Prod.fst h)
  have h_ne_212 : ∀ {p : galois_weight_type L}, E.EncodingSizeBounds m p (E.P ^ e * E.Υ ^ 4) → mem_polar_cone_1 (E.ℛ.pow_100 p _ V) :=
    fun hf => E.ℛ.preserved_under_nonneg_shift V (h_loc_14658 hf) hf.2.2.2.2 h_loc_10340
  have h_loc_21776 : ∀ {p : galois_weight_type L}, E.EncodingSizeBounds m p (E.P ^ e * E.Υ ^ 4) →
      Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 (E.add_residue_representatives V X) reindexed_coordinate_locus) (E.ℛ.pow_100 p _ (E.add_residue_representatives V X)) :=
    fun hf => (E.ℛ.fix (E.add_residue_representatives V X) (h_loc_14658 hf) hf.2.2.2.2 h_loc_7481).mono (fun o o' h => congrArg Prod.fst h)
  have h_loc_3513 : ∀ {p : galois_weight_type L}, E.EncodingSizeBounds m p (E.P ^ e * E.Υ ^ 4) → mem_polar_cone_1 (E.ℛ.pow_100 p _ (E.add_residue_representatives V X)) :=
    fun hf => E.ℛ.preserved_under_nonneg_shift (E.add_residue_representatives V X) (h_loc_14658 hf) hf.2.2.2.2 h_loc_7481
  have h_loc_12380 : ∀ {c : ν → galois_weight_type L}, (∀ z, E.EncodingSizeBounds m (c z) (E.P ^ e)) →
      Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 V reindexed_coordinate_locus) (E.residue_family_element c (fun _ => E.P ^ e) T) :=
    fun hc => com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_loc_14658 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_loc_7037 : ∀ {c : ν → galois_weight_type L}, (∀ z, E.EncodingSizeBounds m (c z) (E.P ^ e)) →
      Ari_102.PrimeLocalAnalysis.bou_100 (exi_114 (E.add_residue_representatives V X) reindexed_coordinate_locus) (E.residue_family_element c (fun _ => E.P ^ e) T) :=
    fun hc => com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_loc_14658 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_loc_13316 : ∀ {c : ν → galois_weight_type L}, (∀ z, E.EncodingSizeBounds m (c z) (E.P ^ e)) → mem_polar_cone_1 (E.residue_family_element c (fun _ => E.P ^ e) T) :=
    fun hc => com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun z _ =>
      E.ℛ.preserved_under_nonneg_shift (T z) (h_loc_14658 (hc z)) (hc z).2.2.2.2 (hTi z)
  have h_loc_6736 : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W X) := com_125.Field.Quantitative_1.valuation_condition_of_local_1 h_loc_20584.1
  obtain ⟨u', hu', ho', h_arg_11230, h_arg_2851⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1629 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_le_3038, h_arg_6275, h_arg_3380⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_mem_1589 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_arg_11230 h_arg_2851 h_le_3038 h_arg_6275 h_arg_3380
  have pow_mul_unit_identity := h_arg_3380 _ (h_loc_3513 hs₁) (h_loc_21776 hs₁)
  have finite_intersection_property := h_arg_6275 _ (variable_mem_family hs₀)
  have weighted_coefficient_identity_1 := h_arg_3380 _ (h_loc_13316 hb) (h_loc_7037 hb)
  have h_loc_6211 := h_arg_2851 _ (h_ne_212 hs₁) (definable_iterate_growth_bounds hs₁)
  have h_loc_11570 := h_arg_11230 _ (variable_mem_family hs₀)
  have h_loc_16690 := h_arg_2851 _ (h_loc_13316 hb) (h_loc_12380 hb)
  have h_loc_10531 := ho'.weighted_matrix_condition_add_2 (ho'.weighted_matrix_condition_add_2 (h_arg_11230 _ (variable_mem_family ha₁)) (h_arg_2851 _ (h_ne_212 ha₀) (definable_iterate_growth_bounds ha₀))) (h_arg_2851 _ (h_loc_13316 ha) (h_loc_12380 ha))
  have h_loc_2817 := h_le_3038.weighted_matrix_condition_add_2 (h_le_3038.weighted_matrix_condition_add_2 pow_mul_unit_identity finite_intersection_property) weighted_coefficient_identity_1
  have h_loc_15424 := ho'.weighted_matrix_condition_add_2 (ho'.weighted_matrix_condition_add_2 h_loc_6211 h_loc_11570) h_loc_16690
  have hlo_172 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have h_le_468 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_468 (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X h_le_6203 hlo_172).1
  have h_loc_1740 : thi_100 (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives V X) o ≠ 1 * E.w.conjugate_integer_family 1 V o + exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives V X) o ≠ 1 * E.w.conjugate_integer_family 1 V o + exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (X o)) =
        fun o => E.w.conjugate_integer_family 1 (E.add_residue_representatives V X) o ≠ E.w.conjugate_integer_family 1 V o + E.w.conjugate_integer_family 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.tau_pos.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.H h_loc_20584, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have pol_110 : 1 ≤ E.sc.T := le_trans map_zeta_ratio hZT
    nlinarith
  have has_matrix_derivative_at_ratio := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.independent_pair_approximation E.ℛ (by omega) (h_loc_14658 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 h_le_6203 h_loc_7481 hH 1
    (Or.inl rfl) (fun x => exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x) h_loc_1740
  have e₁ : (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T) ⊞₂ witt_lift_matrix_condition E.w.W X =
      E.residue_family_element b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.pow_100 s₀ _ X ⊞₂ (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ witt_lift_matrix_condition E.w.W X)) := by
    rw [binary_sum_comm (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ E.ℛ.pow_100 s₀ _ X), h_le_3038.independent_sum_assoc weighted_coefficient_identity_1 (h_le_3038.weighted_matrix_condition_add_2 pow_mul_unit_identity finite_intersection_property),
      binary_sum_comm (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X)), h_le_3038.independent_sum_assoc finite_intersection_property pow_mul_unit_identity]
  have e₂ : (E.ℛ.pow_100 s₁ _ V ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T) ⊞₂ witt_lift_matrix_condition E.w.W X =
      E.residue_family_element b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.pow_100 s₀ _ X ⊞₂ (E.ℛ.pow_100 s₁ _ V ⊞₂ witt_lift_matrix_condition E.w.W X)) := by
    rw [binary_sum_comm (E.ℛ.pow_100 s₁ _ V ⊞₂ E.ℛ.pow_100 s₀ _ X), ho'.independent_sum_assoc h_loc_16690 (ho'.weighted_matrix_condition_add_2 h_loc_6211 h_loc_11570),
      binary_sum_comm (E.ℛ.pow_100 s₁ _ V), ho'.independent_sum_assoc h_loc_11570 h_loc_6211]
  have hd : dist ((E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T) ⊞₂ witt_lift_matrix_condition E.w.W X)
      ((E.ℛ.pow_100 s₁ _ V ⊞₂ E.ℛ.pow_100 s₀ _ X ⊞₂ E.residue_family_element b (fun _ => E.P ^ e) T) ⊞₂ witt_lift_matrix_condition E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := dist_translate_scaled_sum (E.residue_family_element b (fun _ => E.P ^ e) T) (E.ℛ.pow_100 s₀ _ X ⊞₂ (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ witt_lift_matrix_condition E.w.W X))
      (E.residue_family_element b (fun _ => E.P ^ e) T) (E.ℛ.pow_100 s₀ _ X ⊞₂ (E.ℛ.pow_100 s₁ _ V ⊞₂ witt_lift_matrix_condition E.w.W X))
    have h2 := dist_translate_scaled_sum (E.ℛ.pow_100 s₀ _ X) (E.ℛ.pow_100 s₁ _ (E.add_residue_representatives V X) ⊞₂ witt_lift_matrix_condition E.w.W X) (E.ℛ.pow_100 s₀ _ X)
      (E.ℛ.pow_100 s₁ _ V ⊞₂ witt_lift_matrix_condition E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have h_le_13 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.weighted_matrix_compatibility_2 E.S h_loc_6736 hu' hu'' ho' h_le_3038 h_loc_10531 h_loc_15424 h_loc_2817 hd
  have hr1 : ∀ {p : galois_weight_type L} {qq : ℕ} [NeZero qq] (Y : characteristic_locus → mem_of_coordinate_extension E.w.D qq), E.EncodingSizeBounds m p qq → siegel_uniformization_1 Y →
      isi_100 (E.ℛ.pow_100 p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) h_diff.le two_ne_zero).1 h
  have h_loc_10162 : isi_100 (E.residue_family_element a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have h_le_1571 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ map_zeta_ratio (by omega)
  have hnα : isi_100 (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ V ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ V) (E.residue_family_element a (fun _ => E.P ^ e) T)
    have h2 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.cone_sum_le_add (E.ℛ.pow_100 a₁ _ X) (E.ℛ.pow_100 a₀ _ V)
    have h3 := hr1 X ha₁ h_loc_20584
    have h4 := hr1 V ha₀ h_loc_10340
    linarith
  have he := ArithmeticVolume_5.error_mul_scale_sq_le_inv_pow E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (by positivity)
  have hm : isi_100 (E.ℛ.pow_100 a₁ _ X ⊞₂ E.ℛ.pow_100 a₀ _ V ⊞₂ E.residue_family_element a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_diff k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_diff.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_diff.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.number_field_measure_eq]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_le_13, hm.trans hfin]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticModulus

end
