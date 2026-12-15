module

public import P.TendstoCoeffSumSmul_M37836
public import P.WeightSequenceBounds_M17198
public import P.UniformizationCoord_M89846

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

theorem presentation_polynomials (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) (j : ℕ) (hj : j < F.S.r) :
    (weight_sequence_value F j, weight_sequence_value F j) ∈ finite_ball_pairs E.ℛ E.g := by
  have h := F.X.eventually_norm_sub_fderiv_le_second_variable
  have h1 := FiniteMeasureModels.uniformization_right h
  have h2 := FiniteMeasureModels.uniformization_right h1
  have hU : siegel_uniformization_1 fun ω => F.X.U ω := FiniteMeasureModels.uniformization_right h2
  have h_loc_3583 : siegel_uniformization_1 fun ω => F.X.U ω ⟨j, hj⟩ := DiscreteScaleBounds.PrimeResidueWeight.uniformization_coord hU ⟨j, hj⟩
  refine ⟨F.m', F.S.nilpotent_period_map_det_norm_criterion, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j, F.small_range_sequence, h_loc_3583, ?_⟩
  rw [weight_sequence_value, dif_pos hj]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
