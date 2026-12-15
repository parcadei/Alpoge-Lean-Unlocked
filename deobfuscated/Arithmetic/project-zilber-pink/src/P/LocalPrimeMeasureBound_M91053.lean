module
public import P.NumberFieldCoordinateConditions_M90321
import P.PrimePowerResidueConditionMono_M77932
import P.FinitePlaceLogBound_M43654

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem local_prime_measure_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.galois_congruence_condition ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.admissible_observable_pair ω S G n V := by
  exact PrimeDistribution_7.finite_condition_of_log_bound w hreg hR hn

theorem prime_scale_measure_bound (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : w.UltrafilterScale ω S G) {n : ℕ}
    {V : Fin 2 → characteristic_locus → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.galois_congruence_condition ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.parameter_pair_condition_1 ω S G n V β q := by
  exact PrimeDistribution_7.finite_place_log_bound w hreg hR hn

end com_125.Field.Quantitative_1
