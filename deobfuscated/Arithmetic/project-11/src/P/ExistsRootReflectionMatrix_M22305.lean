module

public import P.SquareCornerBounds_M41576

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} {Ξ x y z : M.F}

theorem SquareCornerBounds.exists_root_reflection_matrix (Ξ x : M.F) : SquareCornerBounds Ξ x x := zero_corner_bounds_of_eq (t := 0) rfl
theorem SquareCornerBounds.symm (h : SquareCornerBounds Ξ x y) : SquareCornerBounds Ξ y x := (weighted_pairing_comm Ξ y x).trans h
theorem SquareCornerBounds.trans (h : SquareCornerBounds Ξ x y) (h' : SquareCornerBounds Ξ y z) : SquareCornerBounds Ξ x z :=
  le_antisymm ((weighted_dist_triangle Ξ x y z).trans (by rw [h, h', add_zero])) (matrix_weight_nonneg Ξ x z)
theorem SquareCornerBounds.smul (h : SquareCornerBounds Ξ x y) (c : ℝ≥0) : SquareCornerBounds Ξ (c • x) (c • y) := by rw [SquareCornerBounds, weighted_pairing_smul, h, mul_zero]
theorem tendsto_dist_translate_zero :
    SquareCornerBounds Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_dist_weighted_pairing Ξ x y, tendsto_nhds_unique (tendsto_dist_weighted_pairing Ξ x y)⟩
theorem SquareCornerBounds.weighted_dist_eq_dist_map (h : SquareCornerBounds Ξ x y) (z : M.F) : weighted_pairing Ξ x z = weighted_pairing Ξ y z :=
  le_antisymm ((weighted_dist_triangle Ξ x y z).trans (by rw [h, zero_add]))
    ((weighted_dist_triangle Ξ y x z).trans (by rw [h.symm, zero_add]))

end Ari_102.PrimeLocalAnalysis
