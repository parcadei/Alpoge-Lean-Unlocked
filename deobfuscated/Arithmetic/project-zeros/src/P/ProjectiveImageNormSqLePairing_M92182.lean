module
public import P.RationalMatrixAlgebraConditions_M09698
public import P.SquareCornerBounds_M08298
public import P.LocalSizeAddLe_M30703
import P.DistLeOfObservableFamilyClose_M80661
import P.BoundedMultiplierOfCellBounds_M26407
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.AdjointRelationOfTraceSqEq_M88747
import P.ExistsUniformTraceBound_M30734
import P.FinsetSumCharacterCongr_M50030
import P.ObservableRelationPrimePowerZeroOne_M31879

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

theorem projective_image_norm_sq_le_pairing {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    isi_100 ((FiniteIndexData.global_bound_of_projective_image 1 y).Y X) ^ 2 ≤ matrix_family_bilinear_form (y.Y X) ((FiniteIndexData.global_bound_of_projective_image 1 y).Y X) := by
  show isi_100 (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) ^ 2 ≤ matrix_family_bilinear_form (y.Y X) (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X))
  have hfX : bou_100 X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := PrimeAverages.exists_filtered_generators hX
  have hfw : bou_100 X (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) := bounded_parameter_transform hX.1 hfX 1
  have h_loc_15377 : admissible_parameter (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) := bou_100.parameter_condition_of_local hfw hX.1
  have hpc := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction)
  have exists_norm_reduction : matrix_family_bilinear_form (y.Y X ⊞₂ (1 : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction) (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) =
      isi_100 (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) ^ 2 := by
    rw [signed_indicator_eq_and_abs hB hfX 1]
    exact hpc.2.1
  have pri_108 : B.exi_106 w.A.toNormalizedMeasureAction ⊞₂ B.top w.A.toNormalizedMeasureAction = 0 := by
    rw [binary_sum_comm]
    exact FilteredNilpotentGenerators.adj_100 B
  have hp : HomogeneousEliminationData (B.exi_106 w.A.toNormalizedMeasureAction) (B.top w.A.toNormalizedMeasureAction) (y.Y X) := by
    have h := PrimeIndexedMeasures.elimination_of_disjoint (W := w.A.toNormalizedMeasureAction) (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (HomogeneousEliminationData.opposite_translations_cancel pri_108 hp 0 1).2
  rw [zero_add, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at hsplit
  have h_le_8312 : 0 ≤ matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary characteristic_locus)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : siegel_uniformization_1 (e ∘ X) := siegel_uniformization_1.comp hX (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
    have hF : witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (e ∘ X) :=
      valuation_matrix_eq_of_same_fibers (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact bilinear_form_nonneg_of_equivariant equivariant_valuation_assignment valuation_matrix_le_self hX' h_loc_15377
  have hb := pairing_box_add_of_opposite (mat_100 w.A.toNormalizedMeasureAction 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction)
    ((1 : ℝ≥0) • B.top w.A.toNormalizedMeasureAction)
  rw [hsplit, matrix_family_pairing_comm _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.exi_106 w.A.toNormalizedMeasureAction), exists_norm_reduction,
    matrix_family_pairing_comm _ ((1 : ℝ≥0) • B.top w.A.toNormalizedMeasureAction), bilinear_form_smul_left, FilteredNilpotentGenerators.Is.top (W := w.A.toNormalizedMeasureAction) hB,
    matrix_family_pairing_comm _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg h_le_8312]

end ExtendedRiemannHypothesis_1.Filter.FiniteDistribution
