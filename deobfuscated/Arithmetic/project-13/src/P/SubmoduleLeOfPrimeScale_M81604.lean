module

public import P.CompatibleProjectiveFiltrations_M90152
public import P.UniformTestBounds_M33961
import P.OnePointMapZero_M05655
import P.TendstoOfFlatValuationTransfer_M54098

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem CompatibleProjectiveFiltrations.submodule_le_of_prime_scale {L : OnePoint K → BoundedLieFiltration M} (hL : CompatibleProjectiveFiltrations p L) (ha : one_point_filtration_condition p L) (j : ℕ) (G : SquareSummableGrading M)
    (hG : ∀ i : ℤ, G.finrank_le_sum_local_contributions i = (L (0 : K)).step (i / p ^ j) ∧ G.weight_lt_of_boundary_bound i = (L OnePoint.infty).step (-(i / p ^ j)))
    (n : ℕ) (β : ℝ) :
    ((L (1 : K)).step β).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤ (L (1 : K)).step (β - n / p ^ j) := by
  have adj_100 : Mri_100.compatible_ring_filtrations (L (0 : K)) (L OnePoint.infty) :=
    MatrixSubmodules_1.one_point_map_zero (K := K) p ▸ hL.adj_100 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have ha₀ : ∀ a, (L (0 : K)).exists_computable_theta_level {a} = 0 := MatrixSubmodules_1.one_point_map_zero (K := K) p ▸ ha (0 : ZMod p)
  let S : MatrixSubmodules_1.LocalMatrixApproximation M := ⟨L (0 : K), L OnePoint.infty, L (1 : K), G, 1 / p ^ j,
    fun a => Fin_101.is_compl_step_neg adj_100 (ha₀ a), fun i => by rw [(hG i).1, mul_one_div],
    fun i => by rw [(hG i).2, mul_one_div]⟩
  rw [← mul_one_div]
  exact S.submodule_le_of_prime_scale p rfl ha₀ (v := (1, 1)) (by simp) (MatrixSubmodules_1.controlled_differential_dist_le p hL) n β
omit [IsAlgClosed K] [Algebra (ZMod p) K] [CharP K p] in
theorem grading_filtration_bounds (G : SquareSummableGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).transform_submodule (G.fif_100 (integer_indexed_coefficients K 1 1 n)) ≤ P (j - n) :=
  ⟨MatrixSubmodules_1.integer_coefficients_family_condition G anti h, MatrixSubmodules_1.compatible_action_integer_coefficient G h⟩
end Ari_102.PrimeLocalAnalysis
