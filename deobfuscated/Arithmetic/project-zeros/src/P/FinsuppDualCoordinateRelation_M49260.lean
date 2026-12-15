module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ExistsSiegelUniformizationExtension_M85948

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finsupp_dual_coordinate_relation (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) (hX : E.coordinate_extension_condition X) :
    ∃ (D : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r)) (H : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
      siegel_uniformization_1 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.exists_siegel_uniformization_extension
    (Θ := (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D (E.slice_count r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_7

end
