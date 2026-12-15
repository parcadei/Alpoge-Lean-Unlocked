module

public import P.SquareCornerBounds_M41576

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} {Ξ x y z : M.F}

theorem SquareCornerBounds.exists_root_reflection_matrix (Ξ x : M.F) : SquareCornerBounds Ξ x x :=
  le_antisymm ((projected_distance_le_dist Ξ x x).trans_eq (dist_self x)) (matrix_weight_nonneg Ξ x x)
theorem SquareCornerBounds.symm (h : SquareCornerBounds Ξ x y) : SquareCornerBounds Ξ y x := (weighted_pairing_comm Ξ y x).trans h
theorem SquareCornerBounds.trans (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ y z) : SquareCornerBounds Ξ x z :=
  le_antisymm ((weighted_dist_triangle Ξ x y z).trans_eq (by rw [h, h', add_zero])) (matrix_weight_nonneg Ξ x z)
theorem SquareCornerBounds.smul (h : SquareCornerBounds Ξ x y) (c : ℝ≥0) : SquareCornerBounds Ξ (c • x) (c • y) := by
  unfold SquareCornerBounds at h ⊢
  rw [weighted_pairing_smul, h, mul_zero]
theorem tendsto_dist_translate_zero :
    SquareCornerBounds Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_dist_weighted_pairing Ξ x y, fun h => tendsto_nhds_unique (tendsto_dist_weighted_pairing Ξ x y) h⟩
theorem SquareCornerBounds.weighted_dist_eq_dist_map (h : SquareCornerBounds Ξ x y) (z : M.F) : weighted_pairing Ξ x z = weighted_pairing Ξ y z := by
  have h₁ := weighted_dist_triangle Ξ x y z
  have h₂ := weighted_dist_triangle Ξ y x z
  have h₃ : weighted_pairing Ξ y x = 0 := h.symm
  unfold SquareCornerBounds at h
  linarith

end Ari_102.PrimeLocalAnalysis
