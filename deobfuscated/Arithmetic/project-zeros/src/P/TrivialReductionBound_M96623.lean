module

public import P.UniformizationOfBasisImages_M24480
public import P.ExistsUniformAffineRelationBound_M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistribution_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trivial_reduction_bound (S : rational_scale_bound) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : characteristic_locus → mem_of_coordinate_extension D q) (hX : siegel_uniformization_1 X) :
    ∃ Lt : invariant_pair_family S D, thi_100 (fun o => ∃ j, (Lt.indexed_characteristic_locus o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, h_le_2645, hf, hpr⟩ := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.exists_independent_siegel_lift hq X hX
  obtain ⟨IntegralMatrixHypotheses, h_loc_22855, h_loc_24041⟩ := exists_independent_subset_rank_bound
    (mem_of_coordinate_extension D S.weighted_residue_transform × ((j : Fin S.r) → mem_of_coordinate_extension D (S.N (j + 1))) × (Fin S.r → mem_of_coordinate_extension D S.nilpotent_period_map_det_norm_criterion)) (Loc.exi_114 h_le_2645.1 h_le_2645.2.1)
  have hI : Indep (fun o => f (X o) (W o)) IntegralMatrixHypotheses :=
    h_loc_24041.symm.mono (fun ω ω' h => by
      simp only [exi_114, Prod.mk.injEq] at h
      rw [h.1, h.2]) (FiniteMeasureModels.random_variable_relation_refl IntegralMatrixHypotheses)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (IntegralMatrixHypotheses o).1, fun o => (IntegralMatrixHypotheses o).2.1, fun o => (IntegralMatrixHypotheses o).2.2,
    uniform_pair_iff.mpr ⟨hf, h_loc_22855, hI⟩⟩, hpr⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistribution_3

end
