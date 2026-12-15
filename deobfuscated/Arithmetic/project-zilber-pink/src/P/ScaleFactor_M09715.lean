module
public import P.LocalComponentLifting_M51577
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

def scale_factor (k : ℕ) (lam : ℝ) (μ : ℝ) : ℝ := 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam

def galois_measure_condition : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G L z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    UltrafilterScale ω S G → ω.complex_realization_condition Y (S ^ c)⁻¹ → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → Real.log Y ≤ L →
    2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → ((k : ℝ) * S) ^ c ≤ lam / k →
    lam ^ c ≤ Y → lam ^ 3 ≤ G → EncodingSizeBounds ω S n (fun _ : Unit => q) → 1 ≤ z → Real.log q ≤ z → z ≤ Real.sqrt S →
    w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => exists_uniform_auxiliary_parameters (scale_factor k lam) (1 / (2 * B)) N) (fun _ => q)
      (N * lam * z * L ^ c) (10 * N / S)

end com_125
