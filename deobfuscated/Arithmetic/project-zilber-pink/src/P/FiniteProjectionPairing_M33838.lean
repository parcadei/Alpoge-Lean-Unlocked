module
public import P.RealWeightKernel_M71284
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.WeightedConditionIffElimination_M73663
public import P.ExistsUniformTraceBound_M17797

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]

theorem finite_projection_pairing {I : Finset prime_measure_index} {u : W.M.F} (h : supported_on_variables I u) :
    MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I)) (finite_coordinate_element W I) u :=
  (weighted_condition_iff_elimination (finite_coordinate_compatible_pair I)).1 h.the_104

end com_125
