module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.NonnegOfInvariantApproximation_M63565

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FlatUltrafilterModel

theorem ball_scale_condition.mono (w : FlatUltrafilterModel L) {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : w.ball_scale_condition c' sc g) :
    w.ball_scale_condition c sc g := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  exact ⟨com_125.FiniteMeasureScaleBounds.mono hcc h.1, finite_ball_scale_bound.finite_ball_condition_of_le w h.2 pol_110 hcc⟩

theorem ball_scale_condition.ball_scale_congr (w : FlatUltrafilterModel L) {c : ℕ} {sc sc₁ : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : w.ball_scale_condition c sc g)
    (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) : w.ball_scale_condition c sc₁ g := by
  unfold FlatUltrafilterModel.ball_scale_condition FlatUltrafilterModel.finite_ball_scale_bound FiniteMeasureScaleBounds AdmissibleScale at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem InvariantPairApproximation.exists_approximation_congr (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q a) (h : a = b) : ∃ J' : w.InvariantPairApproximation sc β q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

end FlatUltrafilterModel

theorem uniform_pair_approximation.nonneg_of_invariant_approximation (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)} {R D ε : ℝ}
    (h : w.uniform_pair_approximation J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (∀ α, mem_of_coordinate_extension w.D (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (Ext.lie_word_height_nonneg _ hy.fin) hy.ht

theorem uniform_pair_approximation.compare_pair_approximations (w : FlatUltrafilterModel L) {sc sc' : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.InvariantPairApproximation sc β (q α) (a α)}
    {J' : ∀ α, w.InvariantPairApproximation sc' β (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.uniform_pair_approximation J R D ε) :
    w.uniform_pair_approximation J' R D ε := by
  intro X hX
  have e : w.invariant_approximation_element J' X = w.invariant_approximation_element J X := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, h]
  rw [e]
  exact hP X hX

end com_125.Field.Quantitative_1
