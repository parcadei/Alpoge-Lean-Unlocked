module
public import P.BaseChangeCompatibility_M95510
public import P.LinearFunctionalBoundOfThresholds_M47838

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

section IndexedClassPresentation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility_congr {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.BaseChangeCompatibility ω S n a β q B e) (hab : ∀ P ∈ ω.S, a P = b P) : w.BaseChangeCompatibility ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem FlatUltrafilterModel.BaseChangeCompatibility.mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.BaseChangeCompatibility ω S n a β q B e)
    (hB : B ≤ B') (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, eq_zero_of_rat_mul_integral, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, eq_zero_of_rat_mul_integral, hfe.trans he, hf⟩

theorem FlatUltrafilterModel.BaseChangeCompatibility.base_change_compatibility {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S n a β q B e) (hq : q = q') : w.BaseChangeCompatibility ω S n a β q' B e := by
  subst hq
  exact h

end IndexedClassPresentation

end com_125.Field.Quantitative_1
