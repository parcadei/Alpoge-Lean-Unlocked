module
public import P.UltrascaleValuationFamily_M97227
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.FinsetSumCharacterCongr_M50030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_pair_compatible {K : Type} [Field K] (W : NormalizedMeasureAction K) (B : FilteredNilpotentGenerators) : Mri_100.compatible_ring_filtrations (B.top W) (B.exi_106 W) := by
  show B.top W ⊞₂ B.exi_106 W = 0
  rw [binary_sum_comm]
  exact PrimeIndexedMeasures.boundary_add_top_eq_zero B

theorem filtration_matrix_condition_add {K : Type} [Field K] (W : NormalizedMeasureAction K) (B : FilteredNilpotentGenerators) {y y' : W.M.F}
    (hy : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y) (hy' : Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) y') :
    Mri_100.weighted_witt_matrix_condition (B.top W) (B.exi_106 W) (y ⊞₂ y') :=
  (filtration_pair_compatible W B).weighted_matrix_condition_add_2 hy hy'

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
