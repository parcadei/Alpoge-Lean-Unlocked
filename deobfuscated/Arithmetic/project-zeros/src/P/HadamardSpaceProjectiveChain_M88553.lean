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
theorem hadamard_space_projective_chain : Had_100 (ProjectiveKobayashiChain L) := by
  refine { toCompleteSpace := ContinuousIntegration_2.complete_space_of_chain_completeness, exists_midpoint := fun F G => ?_ }
  obtain ⟨M, -, hM⟩ := ContinuousIntegration_2.exists_chain_shift_lub F G (τ := 1 / 2) (by norm_num)
  exact ⟨M, fun H => by have := hM H; linarith⟩
instance : Had_100 (ProjectiveKobayashiChain L) := hadamard_space_projective_chain

private theorem eq_interpolation_of_dist_sq {F G M : ProjectiveKobayashiChain L} {τ : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hM : ∀ H, dist H M ^ 2 ≤ (1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2
      - τ * (1 - τ) * dist F G ^ 2) : M = Had_100.exists_iterate_stable_prime_subset F G τ := by
  have h1 := hM F
  have h2 := hM G
  simp only [dist_self] at h1 h2
  rw [dist_comm G F] at h2
  have d0 := dist_nonneg (x := F) (y := G)
  apply Had_100.eq_segment_point_of_dist_le hτ
  · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hτ.1 d0) two_ne_zero).1 ?_
    linarith
  · rw [dist_comm]
    refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith [hτ.2]) d0)
      two_ne_zero).1 ?_
    linarith

theorem shifted_lattice_interpolation (F G : ProjectiveKobayashiChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) : IsLUB
    (Set.range fun s => ShiftedValuedLattice.shift (τ * s) F.pt ⊓ ShiftedValuedLattice.shift (-(1 - τ) * s) G.pt)
    (Had_100.exists_iterate_stable_prime_subset F G τ).pt := by
  obtain ⟨M, hl, hM⟩ := ContinuousIntegration_2.exists_chain_shift_lub F G h
  rwa [← eq_interpolation_of_dist_sq h hM]
theorem chart_density_convex_combination (F G : ProjectiveKobayashiChain L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (Had_100.exists_iterate_stable_prime_subset F G τ).compact_chart_density_gluing = (1 - τ) * F.compact_chart_density_gluing + τ * G.compact_chart_density_gluing := by
  set M := Had_100.exists_iterate_stable_prime_subset F G τ
  have hF : dist M F = τ * dist F G := by rw [dist_comm]; exact Had_100.dist_interpolate_1 F G h
  have hG : dist M G = (1 - τ) * dist F G := Had_100.dist_segment_right_1 F G h
  have key : ∀ s : ℝ, 0 ≤ 2 * s * (M.compact_chart_density_gluing - ((1 - τ) * F.compact_chart_density_gluing + τ * G.compact_chart_density_gluing)) := fun s => by
    have c := Had_100.dist_sq_geodesic_le F G (M.shift s) h
    rw [dist_shift_sq, dist_shift_sq, dist_shift_sq, dist_self, hF, hG] at c
    nlinarith
  have a := key 1
  have b := key (-1)
  linarith
theorem density_fiber_closed_convex {c : ℝ} (ne : ∃ F : ProjectiveKobayashiChain L, F.compact_chart_density_gluing = c) :
    Had_100.NonemptyClosedConvexSet {F : ProjectiveKobayashiChain L | F.compact_chart_density_gluing = c} := by
  refine ⟨isClosed_eq continuous_chart_density continuous_const, ?_, ne⟩
  intro F hF G hG t ht
  simp only [Set.mem_ofPred_eq] at hF hG ⊢
  rw [chart_density_convex_combination F G ht, hF, hG]
  ring
end ProjectiveKobayashiChain

end Ari_102
