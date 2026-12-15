module

public import P.WeightSequenceData_M83083
public import P.WeightedMatrixConditionResidue_M40657

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.PlaceMeasure_10
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ana_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
    ∀ u' : E.w.W.M.F, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds u' → Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, bou_100 F.X.V y → Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, mem_polar_cone_1 y → bou_100 F.X.indexed_characteristic_locus y → Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W F.X.V) u' y) →
      E.S.b (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) + E.S.b u' (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ≤
        E.S.b F.tensor_parameter_relations (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ h_loc_23015
  have := E.w.is_dense_of_hypotheses
  have h_loc_4944 : Loc F.X.V := F.X.eventually_norm_sub_fderiv_le_second_variable.1.comp (fun t => t.2.1)
  have h_le_6571 : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W F.X.V) := ⟨_, eventual_residue_model_of_local h_loc_4944, rfl⟩
  have h_loc_19699 : siegel_uniformization_1 F.X.indexed_characteristic_locus := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 F.X.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_9256 := F.local_conditions
  have h_loc_14658 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨h_loc_9256.1, h_loc_9256.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_9256.2.2.2.1⟩
  have h_loc_490 : mem_polar_cone_1 F.tensor_parameter_relations := E.ℛ.preserved_under_nonneg_shift F.X.indexed_characteristic_locus h_loc_14658 h_loc_9256.2.2.2.2 h_loc_19699
  have h_loc_17366 : bou_100 F.X.indexed_characteristic_locus F.tensor_parameter_relations := E.ℛ.fix F.X.indexed_characteristic_locus h_loc_14658 h_loc_9256.2.2.2.2 h_loc_19699
  have h_loc_22556 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W F.X.V) u' F.tensor_parameter_relations := h_loc_23015 _ h_loc_490 h_loc_17366
  have h_mem_1124 : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W F.X.V) u' (witt_lift_matrix_condition E.w.W F.X.V) := hO.weighted_matrix_condition_self
  have h_loc_646 : Mri_100.weighted_witt_matrix_condition u' (witt_lift_matrix_condition E.w.W F.X.V) (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V) := (hO.weighted_matrix_condition_add_2 h_loc_22556 h_mem_1124).symm
  have h_loc_21451 : (F.tensor_parameter_relations ⊞₂ witt_lift_matrix_condition E.w.W F.X.V).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.filtration_sum_projection, h_loc_490.mul_volume_ball_le_lintegral_of_circle_average, (mem_polar_cone_of_local h_loc_4944).mul_volume_ball_le_lintegral_of_circle_average, add_zero]
  have hvol : E.S.compact_chart_density_gluing (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.lagrange_numerator F.lagrange_numerator).2.1
  have hs := EquivariantResidueModel.boundary_sum_le_of_density_zero E.S hu' h_le_6571 hO.symm h_loc_646 h_loc_21451 _ hvol
  rw [hO.double_translate_eq_self h_loc_22556] at hs
  have int_109 : 0 < E.Z := by linarith [E.number_field_measure_eq]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.beta_condition
    positivity
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.PlaceMeasure_10

end
