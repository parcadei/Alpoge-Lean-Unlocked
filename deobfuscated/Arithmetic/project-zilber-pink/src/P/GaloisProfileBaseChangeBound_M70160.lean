module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.BaseChangeCompatibility_M95510
public import P.ErrorBoundTransform_M77087

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

def galois_profile_base_change_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (S G iterated_ratio_closure l : ℝ) (Y q : ℕ) [NeZero q],
    w.UltrafilterScale ω S G → w.extension_set_of_finset ≤ iterated_ratio_closure → 2 ≤ iterated_ratio_closure → Real.log S ≤ iterated_ratio_closure → Real.log G ≤ iterated_ratio_closure →
    ω.BoundedFiltration (l ^ c) (Real.exp iterated_ratio_closure) → w.parameter_size_condition ω Y (S ^ c)⁻¹ → 100 * iterated_ratio_closure ≤ Real.sqrt S → S ^ c ≤ l → l ^ 2 ≤ G →
    l ^ 3 ≤ G → l ^ 4 ≤ G → l ^ c ≤ Y → w.EncodingSizeBounds ω S 1 (fun _ : Unit => q) → Real.log q ≤ iterated_ratio_closure →
    ∃ U : ℝ → ℝ≥0, Measurable U ∧ (∀ μ, U μ ≤ 1) ∧ (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) ∧
      w.BaseChangeCompatibility ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => profile_sequence U) β (fun _ => q) (l * iterated_ratio_closure ^ c) (200 / S)

end com_125.Field.Quantitative_1
