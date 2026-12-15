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

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteScaling

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

private theorem mean_square_shift_cancel {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X)
    {v : w.A.M.F} (wed_100 : bou_100 X v) :
    mat_100 w.A.toNormalizedMeasureAction θ (v ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = v := by
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have h_inj_66 : bou_100 X (θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := (box_cone_and_is_closed_of_bounded_parameters X).1.smul θ _ (bounded_parameter_set_of_loc hX.1)
  have hu : bou_100 X (v ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := (box_cone_and_is_closed_of_bounded_parameters X).1.box _ wed_100 _ h_inj_66
  rw [signed_indicator_eq_and_abs hB hu θ, ← FilteredNilpotentGenerators.Is.top (W := w.A.toNormalizedMeasureAction) hB]
  have pri_108 : B.top w.A.toNormalizedMeasureAction ⊞₂ B.exi_106 w.A.toNormalizedMeasureAction = 0 := FilteredNilpotentGenerators.adj_100 B
  have hp : HomogeneousEliminationData (B.top w.A.toNormalizedMeasureAction) (B.exi_106 w.A.toNormalizedMeasureAction) v :=
    PrimeIndexedMeasures.elimination_of_disjoint (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB wed_100)
  have h1 := (HomogeneousEliminationData.opposite_translations_cancel pri_108 hp 0 θ).2
  rw [zero_add, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at h1
  rw [h1]
  exact FiniteWeights_9.projection_eq_of_optimality (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 wed_100 (fun v _ => le_rfl) (pairing_self_eq_norm_sq _).ge

theorem differential_height_pairing_zero {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) (K : ℝ≥0) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image K (FiniteIndexData.add (y.smul K) (Inv_100.differential_height_data_of_coordinates_2 K))) (y.smul K) 0 := by
  intro X hX
  have wed_100 : bou_100 X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (FiniteIndexData.global_bound_of_projective_image K (FiniteIndexData.add (y.smul K) (Inv_100.differential_height_data_of_coordinates_2 K))).Y X = (y.smul K).Y X :=
    mean_square_shift_cancel K hX wed_100
  rw [h, dist_self]

end ExtendedRiemannHypothesis_1.Filter.FiniteScaling
