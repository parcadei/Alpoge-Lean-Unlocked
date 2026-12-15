module
public import P.RealWeightKernel_M71284
public import P.NumberFieldCoordinateConditions_M14197

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def galois_congruence_and_local_measure_estimates : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G : ℝ), UltrafilterScale ω S G →
    ∀ (t : ℝ) (k Y B i₀ n N' : ℕ) [NeZero (Y * N')],
      S ^ c ≤ t → S ^ c ≤ (k : ℝ) → ((k : ℝ) * t) ^ c ≤ (Y : ℝ) → ω.complex_realization_condition Y (S ^ c)⁻¹ →
      2 ≤ B → (B : ℝ) ≤ S → i₀ + B + 3 ≤ n →
      (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ) → Real.log ((Y * N' : ℕ) : ℝ) ≤ S / 2 →
      local_measure_estimate w ω S n (locus_weight_pair Y N') (real_weight_kernel t ((k : ℝ) * t)) (1 / (2 * (B : ℝ))) i₀ (S⁻¹ ^ 8)
          (2 * Y) t ((k : ℝ) * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) ∧
        galois_congruence_condition ω S n (locus_weight_pair Y N') (Y * N') Y

end com_125
