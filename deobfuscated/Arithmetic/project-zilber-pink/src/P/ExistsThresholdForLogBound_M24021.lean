module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.ScaledFromColsWeightLe_M61185

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

variable (ν : h.LocalDivisorSpaces) (s : Finset (PadicComplexValuation L)) (u : ∀ p : PadicComplexValuation L, (h.A.res p.1.P).M.F)

theorem exists_threshold_for_log_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.measure_bound_condition extension_set_of_finset := by
  exact PlaceMeasure_8.exists_threshold_for_log_bound h

end MaskedCoefficientBounds

end com_125.Field
