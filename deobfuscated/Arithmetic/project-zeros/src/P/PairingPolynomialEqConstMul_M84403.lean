module

public import P.WeightedSequenceElement_M13559
public import P.WeightedMatrixConditionResidue_M40657
public import P.UniformizationOfBasisImages_M24216
public import P.EvalWeightedHomogeneousScale_M73749
public import P.PolarConeSmulAdd_M19620
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.MatrixFamilyPairingComm_M50574

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1 FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zero_nnreal_smul {X : Type*} [MetricSpace X] [MetricCone X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  ContinuousWeights.eq_of_sq_le_of_pairing_le (by rw [MetricCone.gauss_valuation_smul, ContinuousWeights.bilinear_form_zero_right, ContinuousWeights.prime_local_map_zero]; simp)

theorem initial_observable_relation {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (X : invariant_pair_family S D) :
    observable_relation (X.X 0) (exi_114 X.indexed_characteristic_locus X.V) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  funext c
  simp [invariant_pair_family.X, invariant_pair_family.level_integer_value, invariant_pair_family.T, h.1, h.2]

theorem pairing_polynomial_eq_const_mul (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) :
    E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (weight_sequence_element F)) = E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) := by
  have hU : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus (exi_114 F.X.V (exi_114 F.X.A F.X.U))) := F.X.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨h_loc_23015, h_arg_1734, h_arg_7877⟩ := uniform_pair_iff.1 hU
  obtain ⟨hV, hAU, h_arg_11823⟩ := uniform_pair_iff.1 h_arg_1734
  obtain ⟨hA, -, -⟩ := uniform_pair_iff.1 hAU
  have h_loc_9499 : Ari_102.PrimeLocalAnalysis.Indep (exi_114 F.X.indexed_characteristic_locus F.X.V) (exi_114 F.X.A F.X.U) := (Indep.indep_pair_reassoc h_arg_7877 h_arg_11823).1
  have h_loc_7026 : Ari_102.PrimeLocalAnalysis.Indep (exi_114 F.X.indexed_characteristic_locus F.X.V) F.X.A := h_loc_9499.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)
  have h_loc_572 : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus F.X.V) :=
    uniform_pair_iff.2 ⟨h_loc_23015, hV, h_arg_7877.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)⟩
  have h_loc_7251 : siegel_uniformization_1 (exi_114 F.X.A (exi_114 F.X.indexed_characteristic_locus F.X.V)) := uniform_pair_iff.2 ⟨hA, h_loc_572, h_loc_7026.symm⟩
  obtain ⟨u', hu', h_loc_8599, -, h_loc_21313⟩ :=
    ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) h_loc_7251 (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A = 0 := by rw [ht]; exact zero_nnreal_smul _
    rw [show weight_sequence_element F = F.lagrange_numerator ⊞₂ (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A from rfl, h0, box_zero_eq_top]
  have hu : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A) :=
    ⟨(configuration_space.F (Setoid.ker F.X.A)).eval_weighted_homogeneous_scale (F.σ 0).toNNReal,
      eventual_residue_model_closure.scale (eventual_residue_model_of_local hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (eventual_residue_model_of_local hA.1)⟩
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    have h1 := (uniform_pair_iff.1 (uniform_pair_iff.1 h0).2.1).1
    exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_loc_3113 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hBN : mem_polar_cone_1 F.B := E.ℛ.preserved_under_nonneg_shift (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386
  have automorphic_norm_condition_holds : bou_100 (exi_114 F.X.indexed_characteristic_locus F.X.V) F.B :=
    bou_100.mono (E.ℛ.fix (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386) (initial_observable_relation F.X)
  have h_loc_18318 : Loc F.X.indexed_characteristic_locus := h_loc_23015.1
  have hres : ∀ j : ℕ, observable_relation (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus) (exi_114 F.X.indexed_characteristic_locus F.X.V) := by
    intro j ω ω' h
    simp only [exi_114, Prod.mk.injEq] at h
    exact congrArg (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (E.w.conjugate_integer_family 1 (fun _ => x) ω)) h.1
  have h_loc_5759 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) (exi_114 F.X.indexed_characteristic_locus F.X.V)).1
  have h_loc_23518 : bou_100 (exi_114 F.X.indexed_characteristic_locus F.X.V) (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) := by
    refine h_loc_5759.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_5759.smul _ _ ?_
    exact bou_100.mono (bounded_parameter_set_of_loc (h_loc_572.1.smooth_curve_pair_function (hres j))) (hres j)
  have h_loc_4486 : bou_100 (exi_114 F.X.indexed_characteristic_locus F.X.V) ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V) :=
    h_loc_5759.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc hV.1) (coordinate_pair_relation _ _))
  have h_loc_14310 : bou_100 (exi_114 F.X.indexed_characteristic_locus F.X.V) F.lagrange_numerator := h_loc_5759.box _ h_loc_23518 _ h_loc_4486
  have hle_103 := Ext.polar_cone_smul_add E.w.toExt
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} := ⟨by
      have h0 := mem_polar_cone_of_local (W := E.w.W) (Loc.smooth_curve_pair_function hA.1 (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
      rwa [valuation_matrix_const] at h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_loc_18100 : mem_polar_cone_1 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) :=
    h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (h_loc_572.1.smooth_curve_pair_function (hres j)))
  have h_loc_7469 : mem_polar_cone_1 F.lagrange_numerator := h_loc_798.box _ h_loc_18100 _ (h_loc_798.smul _ _ (mem_polar_cone_of_local hV.1))
  have h_mem_2089 := ExtendedRiemannHypothesis_1.EquivariantResidueModel.scaled_distance_comparison E.S hu hu' h_loc_8599 (h_loc_21313 _ h_loc_7469 h_loc_14310) (h_loc_21313 _ hBN automorphic_norm_condition_holds) h_loc_7469.mul_volume_ball_le_lintegral_of_circle_average hBN.mul_volume_ball_le_lintegral_of_circle_average
  have hip : matrix_family_bilinear_form F.B ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
    rw [ContinuousWeights.matrix_family_bilinear_form_smul_right, (bilinear_pair_of_indep h_loc_7026 automorphic_norm_condition_holds).2, mul_zero]
  rw [show weight_sequence_element F = F.lagrange_numerator ⊞₂ (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A from rfl, h_mem_2089, hip, add_zero]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end
