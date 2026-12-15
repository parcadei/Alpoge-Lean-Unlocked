module

public import P.WeightSequenceData_M83083
public import P.BoundedParameterFinsetSum_M46242
public import P.WeightedMatrixConditionResidue_M40657
public import P.PreservedUnderNonnegShift_M98724
public import P.BoundedParameterSetOfLoc_M68071
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.MatrixBoundsOfEntrywiseApprox_M59184
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem tensor_parameter_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ≤ E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.is_dense_of_hypotheses
  have hU := F.X.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_23015 : siegel_uniformization_1 F.X.indexed_characteristic_locus :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := F.X.indexed_characteristic_locus) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : siegel_uniformization_1 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.uniformization_right (E := F.X.indexed_characteristic_locus) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : siegel_uniformization_1 F.X.V :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : Ari_102.PrimeLocalAnalysis.Indep F.X.indexed_characteristic_locus fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (uniform_pair_iff.mp hU).2.2
  have hI : Ari_102.PrimeLocalAnalysis.Indep F.X.indexed_characteristic_locus F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_loc_3446 : siegel_uniformization_1 (exi_114 F.X.V F.X.indexed_characteristic_locus) :=
    uniform_pair_iff.mpr ⟨hV, h_loc_23015, hI.symm⟩
  have h_loc_14658 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.local_conditions.1, F.local_conditions.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.local_conditions.2.2.2.1⟩
  have h_loc_13627 : mem_polar_cone_1 F.tensor_parameter_relations := E.ℛ.preserved_under_nonneg_shift F.X.indexed_characteristic_locus h_loc_14658 F.local_conditions.2.2.2.2 h_loc_23015
  have h_loc_12843 : bou_100 F.X.indexed_characteristic_locus F.tensor_parameter_relations := E.ℛ.fix F.X.indexed_characteristic_locus h_loc_14658 F.local_conditions.2.2.2.2 h_loc_23015
  have hres : ∀ j : ℕ, observable_relation (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) F.X.indexed_characteristic_locus := by
    intro j o o' h
    exact congrArg (fun x : mem_of_coordinate_extension E.w.D F.S.Ω =>
      basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (E.w.conjugate_integer_family 1 (fun _ => x) o)) h
  have h_loc_20487 : ∀ j : ℕ, Loc (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) := fun j => h_loc_23015.1.smooth_curve_pair_function (hres j)
  have h_loc_18100 : mem_polar_cone_1 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.sum_character_mem_polar E.w _ fun j _ =>
      ((com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h := E.w.toMaskedCoefficientBounds) (h_loc_20487 j)).smul _).preserved_under_nonneg_shift
  have h_loc_23518 : bou_100 F.X.indexed_characteristic_locus (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) :=
    com_125.Field.Quantitative_1.subspace_bound_condition.PlaceMeasure_2.bounded_parameter_finset_sum_2 E.w _ fun j _ =>
      Ari_102.PrimeLocalAnalysis.ModularMeasure_3.bounded_and_zero_smul ((bounded_parameter_set_of_loc (h_loc_20487 j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : com_125.Field.Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (t • witt_lift_matrix_condition E.w.W F.X.V) :=
    (com_125.Field.Quantitative_1.valuation_condition_of_local_1 (h := E.w.toMaskedCoefficientBounds) hV.1).smul t
  obtain ⟨u', hu', h_loc_8599, -, h_loc_21313⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_3446 t
  have key := E.S.scaled_distance_comparison hu hu' h_loc_8599 (h_loc_21313 _ h_loc_18100 h_loc_23518) (h_loc_21313 _ h_loc_13627 h_loc_12843) h_loc_18100.mul_volume_ball_le_lintegral_of_circle_average h_loc_13627.mul_volume_ball_le_lintegral_of_circle_average
  have hip : matrix_family_bilinear_form F.tensor_parameter_relations (t • witt_lift_matrix_condition E.w.W F.X.V) = 0 := by
    rw [matrix_family_bilinear_form_smul_right, (bilinear_pair_of_indep hI h_loc_12843).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
    exact mul_nonneg E.g.beta_condition.le (inv_nonneg.mpr (pow_pos h_diff k).le)
  show E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus ⊞₂ t • witt_lift_matrix_condition E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6

end
