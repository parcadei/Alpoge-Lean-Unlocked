module
public import P.SquareCornerBounds_M08298
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.DisjointAverageNormDistBounds_M28661
import P.BoundedParameterSetOfLoc_M68071
import P.ObservableRelationPrimePowerZeroOne_M31879
import P.FinsetSumCharacterCongr_M50030
import P.ExistsUniformTraceBound_M30734
import P.FiniteCoordinateStabilizerFinite_M94947
import P.DistTranslateScaledSum_M19375
import P.MatrixFamilyPairingComm_M10674
import P.FiltrationSumProjection_M65838

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ]

theorem bounded_filtration_map_smul_3 (Z : characteristic_locus → Γ) (c : ℝ≥0) (z : w.A.M.F) : filtration_level_condition_bounded_filtration_map Z (c • z) = c • filtration_level_condition_bounded_filtration_map Z z := by
  have hp := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 z
  have hp1 : bou_100 Z (filtration_level_condition_bounded_filtration_map Z z) := hp.1
  have hp2 : matrix_family_bilinear_form z (filtration_level_condition_bounded_filtration_map Z z) = isi_100 (filtration_level_condition_bounded_filtration_map Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, bou_100 Z u → matrix_family_bilinear_form z u ≤ matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map Z z) u := fun u hu => hp.2.2.1 u hu
  refine FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters Z).1 (box_cone_and_is_closed_of_bounded_parameters Z).2 ((box_cone_and_is_closed_of_bounded_parameters Z).1.smul c _ hp1)
    (fun v wed_100 => ?_) ?_
  · rw [MetricCone.bilinear_form_smul_left, MetricCone.bilinear_form_smul_left]
    exact mul_le_mul_of_nonneg_left (hp3 v wed_100) (NNReal.coe_nonneg c)
  · rw [MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_invariant, hp2]
    exact le_of_eq (by ring)

theorem local_mean_square_smul {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) {u : w.A.M.F} (hu : bou_100 X u) (θ c : ℝ≥0) :
    mat_100 w.A.toNormalizedMeasureAction (c * θ) (c • u) = c • mat_100 w.A.toNormalizedMeasureAction θ u := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hcu : bou_100 X (c • u) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul c _ hu
  rw [signed_indicator_eq_and_abs hB hcu (c * θ), signed_indicator_eq_and_abs hB hu θ, mul_smul, ← MetricCone.smul_metric_cone_box, bounded_filtration_map_smul_3]

theorem invariant_smul_global_bound (c θ : ℝ≥0) (y : Inv_100 w Γ) :
    SquareCornerBounds (global_bound_of_projective_image (c * θ) (Inv_100.smul c y)) (Inv_100.smul c (global_bound_of_projective_image θ y)) 0 := by
  intro X hX
  show dist (mat_100 w.A.toNormalizedMeasureAction (c * θ) (c • y.Y X)) (c • mat_100 w.A.toNormalizedMeasureAction θ (y.Y X)) ≤ 0
  rw [local_mean_square_smul hX (y.fix X hX) θ c, dist_self]

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates.AdmissibleScales
