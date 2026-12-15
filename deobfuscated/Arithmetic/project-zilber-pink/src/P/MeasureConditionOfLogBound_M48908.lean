module
public import P.SmoothHomogeneousPresentation_M64530
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.MeasureConditionOfLogBound_M67088

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
namespace ProjectiveKobayashiChain
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measure_condition_of_log_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G l : ℝ} (hreg : w.UltrafilterScale ω S G)
    (h_le_110 : ∀ P ∈ ω.S, Real.log P ≤ S) : ultrafilter_size_condition w ω S G l := by
  intro β e q q' _ _ B err he hq hq' hlo_172 hB hlo_101 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg (com_125.ProjectiveKobayashiChain.prime_family_estimate_rescaled_profile hS1 h_le_110 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => hlo_172) hB hlo_101 h
  refine base_change_compatibility_mono w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end ProjectiveKobayashiChain
end com_125.Field.Quantitative_1
