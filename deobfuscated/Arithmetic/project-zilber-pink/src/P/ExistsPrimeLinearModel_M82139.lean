module

public import P.PairedIntegralsEqDiagonal_M00083
public import P.ExistsComputableThetaLevel_M05285
import P.FgAdjoinAndIsTranscendenceBasis_M09689

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (nonempty_measure_ultralimit_data)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

variable [W.IsDense] {D : CommonMeasureFamily W} {η l : ℝ} {G : ReductionCompatible W j}
theorem exists_prime_linear_model (h : HomogeneousEliminationData p η l) (hG : Num_100 D η l j G) : Nonempty (PrimeLinearModel D η l G) := by
  obtain ⟨T⟩ := nonempty_measure_ultralimit_data (D.B even_embedding).weight_integral_eq_double_sum _ _ fun g => (lifting_coefficient_eq_fiber_term h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (LocalPrimeMeasures_1.invariant_local_rank_map_of_chart T h hG).scaled_sum_eq_interval_integral T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
