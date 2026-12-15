module
public import P.UltrafilterScaleOfBounds_M44372
public import P.GaloisProfileBaseChangeBound_M70160
public import P.EvalWeightedHomogeneousScale_M55214
public import P.LogMeasureErrorBounds_M23714

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
namespace LocalArithmeticMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_change_compatibility_mono_3 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end LocalArithmeticMeasures
end com_125.Field.Quantitative_1
