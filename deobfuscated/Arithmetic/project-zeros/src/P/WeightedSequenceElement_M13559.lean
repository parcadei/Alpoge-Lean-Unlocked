module

public import P.WeightSequenceData_M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

def weighted_sequence_element (F : E.WeightSequenceData) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • witt_lift_matrix_condition E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def coloring_weight (F : E.WeightSequenceData) {m : ℕ} (C : characteristic_locus → Fin m) : E.w.W.M.F :=
  (prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • witt_lift_matrix_condition E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W C

def weight_sequence_element (F : E.WeightSequenceData) : E.w.W.M.F := F.lagrange_numerator ⊞₂ (F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.A

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GaloisMeasures_1

end
