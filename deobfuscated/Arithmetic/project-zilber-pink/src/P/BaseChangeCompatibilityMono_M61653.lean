module
public import P.GaloisProfileBaseChangeBound_M70160
public import P.ProfileTruncationLe_M77227

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
namespace ProjectiveKobayashiChain
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem base_change_compatibility_mono (w : FlatUltrafilterModel L) {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, eq_zero_of_rat_mul_integral, hsum.trans he, hP⟩

end ProjectiveKobayashiChain
end com_125.Field.Quantitative_1
