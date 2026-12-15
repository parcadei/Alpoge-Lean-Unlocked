module
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def galois_measure_condition_1 : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    UltrafilterScale ω S G → 100 ≤ T → T ^ c ≤ S → ω.complex_realization_condition Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T → 1 ≤ j → j ≤ n →
    1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) (fun _ => q) (hi * T ^ c) T⁻¹

end com_125
