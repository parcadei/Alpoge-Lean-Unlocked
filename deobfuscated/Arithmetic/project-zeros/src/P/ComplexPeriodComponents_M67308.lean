module

public import P.IntegralMatrixRealization_M20465
public import P.FoldrAddMem_M87401
public import P.ExistsUniformWeightPowerBound_M80754
public import P.ResidueErrorProjectionEq_M58109
public import P.PairingPolynomialEqConstMul_M84403
public import P.WeightSequenceBounds_M17198
public import P.PreservedUnderNonnegShift_M98724
public import P.ExistsUniformTraceBound_M30734
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumMemCone_M52545

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FieldMeasureBounds_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldIntegration

variable {E : BlowupSequenceOpenCover L}

theorem gluing_trace_uniformization (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := by
  have h := F.X.uniformization_of_basis_images F.S.r le_rfl
  let e : ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ≃
      ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : siegel_uniformization_1 (exi_114 (fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h e
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem uniform_initial_coordinate (F : E.WeightSequenceData) : siegel_uniformization_1 (F.X.X 0) := by
  have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have h1 := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.snd h)
  exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, by omega⟩

def weight_sequence_component (F : E.WeightSequenceData) (k : Fin F.S.r) :=
  exi_114 (fun ω (j : Fin F.S.r) => IntegralMatrixRealization F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem uniform_weight_sequence_pair (F : E.WeightSequenceData) (k : Fin F.S.r) : siegel_uniformization_1 (exi_114 (fun ω => F.X.U ω k) (weight_sequence_component F k)) := by
  have hU := gluing_trace_uniformization F
  have key := PrimeIndexedMeasures.uniform_comp_bijective hU
    (f := fun x : ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem observable_relation_matrix_realization (F : E.WeightSequenceData) (k j : Fin F.S.r) : observable_relation (IntegralMatrixRealization F j) (weight_sequence_component F k) := by
  intro ω ω' h
  simp only [weight_sequence_component, exi_114, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem observable_relation_of_ne_1 (F : E.WeightSequenceData) {j k : Fin F.S.r} (hj : j ≠ k) :
    observable_relation (fun ω => F.X.U ω j) (weight_sequence_component F k) := by
  intro ω ω' h
  simp only [weight_sequence_component, exi_114, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev thr_101 (F : E.WeightSequenceData) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • witt_lift_matrix_condition E.w.W fun ω => F.X.U ω j

abbrev complex_period_components (F : E.WeightSequenceData) : E.w.W.M.F :=
  E.residue_family_element (fun j : Fin F.S.r => F.e j) (fun _ => F.S.nilpotent_period_map_det_norm_criterion) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • weight_sequence_function F

theorem inv_smul_weight_eq_sum (F : E.WeightSequenceData) : E.A⁻¹ • weight_sequence_element_1 F = prime_power_fiber_scaling_finset_sum Finset.univ (thr_101 F) := by
  unfold weight_sequence_element_1
  rw [com_125.smul_finset_sum_character]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem cartan_matrix_a_pos_def (E : BlowupSequenceOpenCover L) : 0 < E.A := by
  unfold BlowupSequenceOpenCover.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.beta_condition (by linarith [E.number_field_measure_eq]))

theorem pairing_scaled_weight_eq (F : E.WeightSequenceData) (hr : F.S.r ≠ 0) :
    F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (complex_period_components F).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ (E.A⁻¹ • weight_sequence_element_1 F).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (complex_period_components F)) (E.S.dist_le_of_rare_residue_error (E.A⁻¹ • weight_sequence_element_1 F)) = matrix_family_bilinear_form (complex_period_components F) (E.A⁻¹ • weight_sequence_element_1 F) := by
  have hP := gluing_trace_uniformization F
  have hZU : ∀ j : Fin F.S.r, siegel_uniformization_1 fun ω => (IntegralMatrixRealization F j ω, F.X.U ω j) := fun j => (joint_iff_marginals_and_independence.1 hP).1 j
  have h_mem_505 : ∀ j : Fin F.S.r, Loc (IntegralMatrixRealization F j) := fun j => (siegel_uniformization_1.exists_level_three_translate (hZU j)).1
  have h_loc_3583 : ∀ j : Fin F.S.r, siegel_uniformization_1 fun ω => F.X.U ω j := fun j => siegel_uniformization_1.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_loc_3583 j).1
  have h_loc_24386 := uniform_initial_coordinate F
  have h_loc_3113 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hBN : mem_polar_cone_1 F.B := E.ℛ.preserved_under_nonneg_shift (F.X.X 0) h_loc_3113 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386
  have hle_103 := Ext.polar_cone_smul_add E.w.toExt
  have h_loc_798 : BoxCone {x : E.w.W.M.F | mem_polar_cone_1 x} := ⟨by
      have h0 := mem_polar_cone_of_local (W := E.w.W)
        (Loc.smooth_curve_pair_function (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : characteristic_locus => ()) (fun _ _ _ => rfl))
      rwa [valuation_matrix_const] at h0, fun c x hx => hle_103.2.2 c x hx, fun x hx y hy => hle_103.2.1 x y hx hy⟩
  have h_loc_5609 : ∀ j : Fin F.S.r, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have h_mem_710 : ∀ j : Fin F.S.r, mem_polar_cone_1 (E.ℛ.pow_100 (F.e j) F.S.nilpotent_period_map_det_norm_criterion fun ω => F.X.U ω j) := fun j =>
    E.ℛ.preserved_under_nonneg_shift _ (h_loc_5609 j) F.small_range_sequence (h_loc_3583 j)
  have h_loc_21359 : ∀ j : Fin F.S.r, bou_100 (fun ω => F.X.U ω j) (E.ℛ.pow_100 (F.e j) F.S.nilpotent_period_map_det_norm_criterion fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_loc_5609 j) F.small_range_sequence (h_loc_3583 j)
  have h_loc_6434 : mem_polar_cone_1 (complex_period_components F) :=
    h_loc_798.box _ (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_mem_710 j) _
      (h_loc_798.smul _ _ (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (h_mem_505 j))))
  have h_le_5601 : mem_polar_cone_1 (E.A⁻¹ • weight_sequence_element_1 F) :=
    h_loc_798.smul _ _ (h_loc_798.prime_power_fiber_scaling_finset_sum fun j _ => h_loc_798.smul _ _ (mem_polar_cone_of_local (hLU j)))
  refine ⟨hBN.mul_volume_ball_le_lintegral_of_circle_average, h_loc_6434.mul_volume_ball_le_lintegral_of_circle_average, h_le_5601.mul_volume_ball_le_lintegral_of_circle_average, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (thr_101 F i) ∧ Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds u' ∧
      Mri_100.compatible_ring_filtrations (thr_101 F i) u' ∧ Mri_100.weighted_witt_matrix_condition (thr_101 F i) u' (complex_period_components F) ∧
      ∀ j ∈ Finset.univ, Mri_100.weighted_witt_matrix_condition (thr_101 F i) u' (thr_101 F j) := by
    intro i
    obtain ⟨u', hu', h_loc_8599, h_loc_19227, h_loc_21313⟩ :=
      ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) (uniform_weight_sequence_pair F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have h_loc_17132 := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) (weight_sequence_component F i)).1
    have hK : BoxCone {y : E.w.W.M.F | Mri_100.weighted_witt_matrix_condition (thr_101 F i) u' y} :=
      ⟨h_loc_21313 0 h_loc_798.zero h_loc_17132.zero, fun c x hx => h_loc_8599.weighted_matrix_condition_smul_2 hx c,
        fun x hx y hy => h_loc_8599.weighted_matrix_condition_add_2 hx hy⟩
    refine ⟨u', Quantitative_1.satisfies_masked_bounds.smul (Quantitative_1.valuation_condition_of_local_1 (hLU i)) _, hu', h_loc_8599, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.prime_power_fiber_scaling_finset_sum fun j _ => ?_) _ (hK.smul _ _ (hK.prime_power_fiber_scaling_finset_sum fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact h_loc_19227 _ (h_loc_21359 j)
        · exact h_loc_21313 _ (h_mem_710 j) (bou_100.mono (h_loc_21359 j) (observable_relation_of_ne_1 F hj))
      · exact h_loc_21313 _ (h_loc_798.smul _ _ (mem_polar_cone_of_local (h_mem_505 j)))
          (h_loc_17132.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (h_mem_505 j)) (observable_relation_matrix_realization F i j)))
    · by_cases hj : j = i
      · subst hj; exact h_loc_8599.weighted_matrix_condition_self
      · exact h_loc_21313 _ (h_loc_798.smul _ _ (mem_polar_cone_of_local (hLU j)))
          (h_loc_17132.smul _ _ (bou_100.mono (bounded_parameter_set_of_loc (hLU j)) (observable_relation_of_ne_1 F hj)))
  choose u' hu' using hgr
  rw [inv_smul_weight_eq_sum F]
  exact ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisAutomorphism.exists_compatible_weighted_pairs E.S Finset.univ (thr_101 F) u' (complex_period_components F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end FieldIntegration

theorem weight_sequence_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F)) + matrix_family_bilinear_form F.B (ArithmeticDistribution.weight_sequence_element_1 F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent ((ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F) ⊞₂ ArithmeticDistribution.weight_sequence_element_1 F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := AdditiveHaar.exists_uniform_weight_power_bound (L := L)
  obtain ⟨k', c2, hR⟩ := rare_residue_pairing_bound (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have hlo_101 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.beta_condition
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : ArithmeticDistribution.weight_sequence_element_1 F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [ArithmeticDistribution.weight_sequence_element_1, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
    rw [h0, box_zero_eq_top, bilinear_form_zero_right]
    linarith
  obtain ⟨power_bounds_of_rank_le, nu, nhds_within_eq_of_generation_bounds⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨mul_pair_indexed_matrix_apply, mu, monodromy_sup, h_loc_20176⟩ := FieldIntegration.pairing_scaled_weight_eq F hr
  have hA := FieldIntegration.cartan_matrix_a_pos_def E
  have h_loc_18478 : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F = E.A • FieldIntegration.complex_period_components F := by
    unfold ArithmeticDistribution.weight_sequence_element_2
    rw [FieldIntegration.complex_period_components, smul_metric_cone_box, h_loc_18478]
  have specialize_coefficients : (ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F) ⊞₂ ArithmeticDistribution.weight_sequence_element_1 F =
      E.A • (FieldIntegration.complex_period_components F ⊞₂ E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) := by
    rw [smul_metric_cone_box, ← ex, h_loc_18478]
  have h_loc_6380 : matrix_family_bilinear_form F.B (ArithmeticDistribution.weight_sequence_element_1 F) = (E.A : ℝ) * matrix_family_bilinear_form F.B (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) := by
    rw [ContinuousWeights.matrix_family_bilinear_form_smul_right, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have h_loc_254 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (FieldIntegration.complex_period_components F)) (E.S.dist_le_of_rare_residue_error (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F)) -
      matrix_family_bilinear_form (FieldIntegration.complex_period_components F) (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) ≤ (E.Z ^ k')⁻¹ := by
    rw [h_loc_20176, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (FieldIntegration.complex_period_components F) (E.A⁻¹ • ArithmeticDistribution.weight_sequence_element_1 F) mul_pair_indexed_matrix_apply mu monodromy_sup power_bounds_of_rank_le nu
    nhds_within_eq_of_generation_bounds h_loc_254
  rw [specialize_coefficients, ex, h_loc_6380]
  exact h

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FieldMeasureBounds_1

end
