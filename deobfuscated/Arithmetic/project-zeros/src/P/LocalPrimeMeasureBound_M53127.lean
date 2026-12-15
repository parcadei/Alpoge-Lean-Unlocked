module
public import P.NumberFieldCoordinateConditions_M14197
import P.FinitePlaceLogBound_M06791

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem local_prime_measure_bound (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {V : Fin 2 → characteristic_locus → ℤ}
    {q finite_place_sum : ℕ} [NeZero q] (hR : galois_congruence_condition ω S n V q finite_place_sum) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    admissible_observable_pair w ω S G n V := by
  exact PrimeDistribution_7.finite_condition_of_log_bound w hreg hR hn

theorem prime_scale_measure_bound (w : FlatUltrafilterModel) {ω : indexed_polynomial_family_parameter_condition} {S G : ℝ} (hreg : UltrafilterScale ω S G) {n : ℕ} {V : Fin 2 → characteristic_locus → ℤ}
    {q finite_place_sum : ℕ} [NeZero q] (hR : galois_congruence_condition ω S n V q finite_place_sum) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    parameter_pair_condition_1 w ω S G n V q := by
  exact PrimeDistribution_7.finite_place_log_bound w hreg hR hn

end com_125
