module

public import P.ExistsLargeParameterThreshold_M36796
import P.ConfigurationMeasureOfMoveCompatibilit_M06140

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

namespace NormalizedMeasureModel
variable {m : NormalizedMeasureModel prime_measure_index} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J)
  (h : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ)
  {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)
include blo_104 h r
theorem normalized_measure_condition.witt_filtration_finset_prod : configuration_measure_condition_1 configuration_space.EventualResidueModel F :=
  blo_104.configuration_measure_of_move_compatibility h r
end NormalizedMeasureModel

end Ari_102
