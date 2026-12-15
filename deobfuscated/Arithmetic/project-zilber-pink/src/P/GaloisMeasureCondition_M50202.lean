module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.BaseChangeCompatibility_M95510
public import P.ScaleFactor_M09715

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def galois_measure_condition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure z lam : ℝ) (Y n B N k q : ℕ) [NeZero q],
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → w.parameter_size_condition ω Y (S ^ c)⁻¹ → 2 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure →
    Real.log Y ≤ iterated_ratio_closure → 2 ≤ B → 2 * B + 5 ≤ n → (n : ℝ) ≤ Real.sqrt S → (N : ℝ) ≤ Real.sqrt S → S ^ c ≤ k →
    ((k : ℝ) * S) ^ c ≤ lam / k → lam ^ c ≤ Y → lam ^ 3 ≤ G → w.EncodingSizeBounds ω S n (fun _ : Unit => q) → 1 ≤ z →
    Real.log q ≤ z → z ≤ Real.sqrt S →
    w.BaseChangeCompatibility ω S n (fun (_ : Nat.Primes) (_ : Unit) => com_125.exists_uniform_auxiliary_parameters (com_125.scale_factor k lam) (1 / (2 * B)) N) β
      (fun _ => q) (N * lam * z * iterated_ratio_closure ^ c) (10 * N / S)

end com_125.Field.Quantitative_1
