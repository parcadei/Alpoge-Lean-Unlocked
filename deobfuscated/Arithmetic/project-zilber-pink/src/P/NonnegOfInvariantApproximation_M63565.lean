module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem FiniteMeasureScaleBounds.mono {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : FiniteMeasureScaleBounds c' sc g) : FiniteMeasureScaleBounds c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, h_loc_12435, h_loc_22088, h_le_6179, h_mem_1573, hlo, h_loc_5707, hY⟩ := h
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have ten_101 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
    nlinarith
  have h_exists_94 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_loc_8098 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos ten_101), hτ⟩, hK, h_loc_12435, le_trans ten_101 h_loc_22088, le_trans h_exists_94 h_le_6179,
    le_trans h_exists_94 h_mem_1573, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := h_loc_5707 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos ten_101
  nlinarith

theorem FiniteMeasureScaleBounds.ball_scale_congr {c : ℕ} {sc sc₁ : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : FiniteMeasureScaleBounds c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    FiniteMeasureScaleBounds c sc₁ g := by
  unfold FiniteMeasureScaleBounds AdmissibleScale at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem uniform_pair_approximation.nonneg_of_invariant_approximation (w : FlatUltrafilterModel) {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)} {R D ε : ℝ}
    (h : w.uniform_pair_approximation J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := finsupp_dual_coordinate_relation (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (SubspaceDegree.degree_nonneg_of_rank_zero w.d hy.fin) hy.ht

theorem FlatUltrafilterModel.InvariantPairApproximation.exists_approximation_congr (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    (h : a = b) : ∃ J' : w.InvariantPairApproximation sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem uniform_pair_approximation.compare_pair_approximations (w : FlatUltrafilterModel) {sc sc' : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)}
    {J' : ∀ α, w.InvariantPairApproximation sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.uniform_pair_approximation J R D ε) :
    w.uniform_pair_approximation J' R D ε := by
  intro X hX
  have e : w.invariant_approximation_element J' X = w.invariant_approximation_element J X := by
    simp only [FlatUltrafilterModel.invariant_approximation_element, h]
  rw [e]
  exact hP X hX

end com_125
