module

public import P.IntegrableOnPositiveRay_M56139
import P.ExistsSubmoduleOfNormalizedGapBasis_M95647
import P.ResidueWeightEstimate_M45841

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace ProjectiveKobayashiChain
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem hadamard_space_projective_chain : Had_100 (ProjectiveKobayashiChain L) where
  toCompleteSpace := ContinuousIntegration_2.complete_space_of_chain_completeness
  exists_midpoint F G := by
    obtain ⟨M, -, cn⟩ := ContinuousIntegration_2.exists_chain_shift_lub F G (τ := 1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨M, fun H => by linarith [cn H]⟩
instance : Had_100 (ProjectiveKobayashiChain L) := hadamard_space_projective_chain
theorem shifted_lattice_interpolation (F G : ProjectiveKobayashiChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftedValuedLattice.shift (τ * s) F.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) G.pt)
    (Had_100.exists_iterate_stable_prime_subset F G τ).pt := by
  obtain ⟨M, lub, cn⟩ := ContinuousIntegration_2.exists_chain_shift_lub F G h
  have h₁ := cn F
  have h₂ := cn G
  rw [dist_self] at h₁ h₂
  rw [dist_comm G M, dist_comm G F] at h₂
  rwa [← Had_100.eq_segment_point_of_dist_le h (p := M) (le_of_sq_le_sq (by linarith) (mul_nonneg h.1 dist_nonneg))
    (le_of_sq_le_sq (by linarith) (mul_nonneg (sub_nonneg.2 h.2) dist_nonneg))]
theorem chart_density_convex_combination (F G : ProjectiveKobayashiChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (Had_100.exists_iterate_stable_prime_subset F G τ).compact_chart_density_gluing = (1 - τ) * F.compact_chart_density_gluing + τ * G.compact_chart_density_gluing := by
  by_contra ne
  set M := Had_100.exists_iterate_stable_prime_subset F G τ
  set e := (1 - τ) * F.compact_chart_density_gluing + τ * G.compact_chart_density_gluing - M.compact_chart_density_gluing with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := Had_100.dist_sq_geodesic_le F G (F.shift s) h
    rw [dist_shift_sq, dist_shift_sq, dist_shift_sq, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem density_fiber_closed_convex {c : ℝ} (ne : ∃ F : ProjectiveKobayashiChain L, F.compact_chart_density_gluing = c) : Had_100.NonemptyClosedConvexSet {F : ProjectiveKobayashiChain L | F.compact_chart_density_gluing = c} where
  closed := isClosed_eq continuous_chart_density continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [chart_density_convex_combination F G h, hF, hG]; ring
  ne := ne
end ProjectiveKobayashiChain

end Ari_102
