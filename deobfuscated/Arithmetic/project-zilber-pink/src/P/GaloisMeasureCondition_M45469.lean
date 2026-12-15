module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.BaseChangeCompatibility_M95510
public import P.GaloisMeasureCondition_M05108

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def galois_measure_condition_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G T lo hi : ℝ) (Y n j q : ℕ) [NeZero q],
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ T → 100 ≤ T → T ^ c ≤ S → w.parameter_size_condition ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ j → j ≤ n → 1 ≤ lo → (S * hi / lo) ^ c ≤ lo → lo < hi → (hi * S) ^ c ≤ Y → (hi * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (hi * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T →
    w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => bal_100 j (Set.Ioc lo hi)) β (fun _ => q) (hi * T ^ c) T⁻¹

end com_125.Field.Quantitative_1
