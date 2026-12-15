module

public import P.RationalAdjointSpan_M30052
import P.ExistsBranchedFibersAndPullback_M88634

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem GaloisEquivariantPlaneData.bounded_projective_filtration (P : GaloisEquivariantPlaneData p M) (j : OnePoint (ZMod p)) :
    is_bounded_integral_filtration (P.H j) ((p + 1) * P.c.R) :=
  ProjectiveResidueMatrices.bounded_projective_filtration P j
theorem GaloisEquivariantPlaneData.bounded_reindexed_plane_filtration (P : GaloisEquivariantPlaneData p M) : is_bounded_integral_filtration P.reindexed_weighted_element ((p ^ 2 + 3 * p + 1) * P.c.R) := by
  rw [show (p ^ 2 + 3 * p + 1) * P.c.R = (p + 1) * ((p + 1) * P.c.R) + p * P.c.R by ring]
  exact (ProjectiveResidueMatrices.integral_filtration_at_infty P).box (P.c.is_integral_of_jet_coordinates.smul p)
theorem GaloisEquivariantPlaneData.plane_rank_succ_le (P : GaloisEquivariantPlaneData p M) (n : ℕ) : Fin_101.eta_100 (P.E (n + 1)) ≤ Fin_101.eta_100 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), Fin_101.eta_100 (P.reindexed_weighted_element.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (ProjectiveResidueMatrices.rank_le_shifted_rank P (n + 1)).trans (add_le_add (ProjectiveResidueMatrices.successive_quotient_rank_le P) le_rfl)
theorem GaloisEquivariantPlaneData.compare_local_measure_profiles (P : GaloisEquivariantPlaneData p M) : ∀ᶠ n : ℕ in atTop, Fin_101.eta_100 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.paired_integrals_eq_diagonal - (n + 1) * exists_separating_dot_product P.reindexed_weighted_element ((p ^ 2 + p + 1) * P.c.R) +
      sum_prod_dot_product P.reindexed_weighted_element ((p ^ 2 + p + 1) * P.c.R) := by
  refine eventually_atTop.2 ⟨_, fun n hn => le_trans ?_
    (weighted_atlas_transform.ProjectiveResidueMatrices.triangular_sum_estimate P.bounded_reindexed_plane_filtration (s := 2 * p * P.c.R) ?_ hn)⟩
  · clear hn
    induction n with
    | zero => simpa [ProjectiveResidueMatrices.initial_quotient_eq_bot, Fin_101.bottom_weight_eq_zero] using ProjectiveResidueMatrices.rank_le_shifted_rank P 0
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1)]
      exact (P.plane_rank_succ_le n).trans (add_le_add ih le_rfl)
  · push_cast
    ring
end Ari_102.PrimeLocalAnalysis
