module

public import P.WeightedSequenceElement_M13559
public import P.ObservableWeightCoordinate_M23326

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rank_correction_bound {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) :
    ∀ {m : ℕ} (C : characteristic_locus → Fin m), siegel_uniformization_1 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      observable_relation C (fun ω => (F.X.V ω, F.X.A ω)) →
      observable_relation (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      weighted_sequence_element F ⊞₂ coloring_weight F C = weight_sequence_element F := by
  intro m C hU hC h_le_2823
  rw [WittRootIndices.joint_weight_observable_bound F C hU hC h_le_2823, WittRootIndices.valuation_weight_sum_identity F]
  unfold prime_power_fiber_scaling_finset_sum
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [WittRootIndices.observable_weight_coordinate F C hC h_le_2823 hj]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end
