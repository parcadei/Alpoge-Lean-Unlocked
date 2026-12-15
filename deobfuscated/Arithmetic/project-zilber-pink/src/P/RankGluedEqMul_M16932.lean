module
public import P.LogQuadraticBound_M64423
import P.ProductNeZero_M45986
import P.PullInvariantsAndDegree_M11309

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

namespace SaturatedSiegelFamilyData
variable (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M)
theorem glue_const (S : M.Sub Unit) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (const S).exists_glued_residue_data g q = deriv_eq_sum_of_weighted_sum fun _ => S := PolynomialMatrixAction.glue_const hg S q
section
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem glued_residue_data_eq_mapped_truncation (q : ℕ) : Monotone fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix g e)).map (trunc K q e) :=
  PolynomialMatrixAction.monotone_truncated_subspaces (PolynomialMatrixAction.exists_chart_for_parameter_fiber 𝔟 hg) q
theorem rank_glued_eq_mul (q : ℕ) : Fin_101.eta_100 (𝔟.exists_glued_residue_data g q) = q * 𝔟.exi_111 := PolynomialMatrixAction.rank_glued_eq_mul 𝔟 hg q
theorem matrix_coordinate_fiber_eq : (𝔟.exists_glued_residue_data g 1).map (exists_geometric_bound_of_generators K 1 0) = 𝔟.exi_113 (matrix_coordinate_pair g) := PolynomialMatrixAction.matrix_coordinate_fiber_eq 𝔟 hg
theorem map_trunc_residue_data {q q' : ℕ} (h : q ≤ q') : (𝔟.exists_glued_residue_data g q').map (trunc K q q') = 𝔟.exists_glued_residue_data g q := by
  simpa only [PolynomialMatrixAction.residue_coordinate_eq 𝔟 hg] using PolynomialMatrixAction.linear_coeff_map_trunc _ h
theorem monomial_shift_residue (q i : ℕ) : (𝔟.exists_glued_residue_data g (q + i)).exi_108 (rectangular_polynomial_matrix (X ^ i) q (q + i)) = 𝔟.exists_glued_residue_data g q := by
  simpa only [PolynomialMatrixAction.residue_coordinate_eq 𝔟 hg] using PolynomialMatrixAction.map_coeff_matrix_pow _ q i
theorem analytic_expansion_mul (r : K[X]) (q : ℕ) : (𝔟.exists_glued_residue_data g q).map (rectangular_polynomial_matrix r q q) ≤ 𝔟.exists_glued_residue_data g q := by
  simpa only [PolynomialMatrixAction.residue_coordinate_eq 𝔟 hg] using PolynomialMatrixAction.map_coeff_matrix_le _ r q
end
theorem glued_residue_data_le {𝔟 h_loc_9128 : SaturatedSiegelFamilyData M} (h : 𝔟 ≤ h_loc_9128) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    𝔟.exists_glued_residue_data g q ≤ h_loc_9128.exists_glued_residue_data g q :=
  iSup_mono fun e => int_102.Sub.map_monomial_1 _ (int_102.Sub.monotone_setoid_comap _ (le_iff_pointwise.1 h e))
theorem tendsto_finite_rank_measure_1 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (exists_uniform_weight_relation : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ)
    (Λ : ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => Fin_101.eta_100 (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).exi_108 (induced_rectangular_matrix (g v) (q v) _)) -
      Fin_101.eta_100 (𝔟.b e)) atTop (𝓝 (∑ v, Fin_101.eta_100 (M := M) (𝔟.exists_glued_residue_data (g v) (q v) ⊓ Λ v))) :=
  PolynomialMatrixAction.tendsto_finite_rank_measure_1 𝔟 q hg exists_uniform_weight_relation Λ
section
variable {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
include hφ
theorem _root_.Ari_102.weighted_atlas_transform.exists_bounded_ratio_on_subspace (ι : Type) [Fintype ι] (A : M.Sub ι) : Fin_101.eta_100 (M := N) (φ.app ι A) = Fin_101.eta_100 A :=
  PolynomialMatrixAction.exists_bounded_ratio_on_subspace φ hφ A
theorem hom_apply_fiber (p : K × K) : (𝔟.hom φ).exi_113 p = φ.app Unit (𝔟.exi_113 p) :=
  (iSup_congr fun _ => (φ.map_polynomial_action _ _).symm).trans (PolynomialMatrixAction.app_finite_sup φ hφ _).symm
theorem glued_residue_data_hom (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (𝔟.hom φ).exists_glued_residue_data g q = φ.app (Fin q) (𝔟.exists_glued_residue_data g q) := by
  exact (iSup_congr fun e => by rw [φ.map_polynomial_action, φ.matrix_identity_2]; rfl).trans (PolynomialMatrixAction.app_finite_sup φ hφ _).symm
theorem coefficient_bound_invariant_1 : (𝔟.hom φ).exi_111 = 𝔟.exi_111 ∧ ((𝔟.hom φ).polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle) ∧ (𝔟.hom φ).coefficient_bound_of_algebraic_independence = 𝔟.coefficient_bound_of_algebraic_independence :=
  PolynomialMatrixAction.coefficient_bound_invariant fun e => PolynomialMatrixAction.exists_bounded_ratio_on_subspace φ hφ (𝔟.b e)
end
theorem finite_fiber_matrix_action (γ : GL (Fin 2) K) (p : K × K) :
    (𝔟.exists_polynomial_mobius_transform γ).exi_113 p = 𝔟.exi_113 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  iSup_congr fun e => by
    change ((𝔟.b e).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e)).map _ = _
    rw [int_102.Sub.ring_map_comp_compatible, binary_monomial_row_mul_symmetric_power]
theorem glued_residue_data_mobius_invariant (γ : GL (Fin 2) K) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) :
    (𝔟.exists_polynomial_mobius_transform γ).exists_glued_residue_data (g * γ) q = 𝔟.exists_glued_residue_data g q :=
  iSup_congr fun e => by
    change (((𝔟.b e).map (symmetric_power_matrix (γ : Matrix (Fin 2) (Fin 2) K) e)).exi_108 _).map _ = _
    rw [symmetric_power_matrix_mul, ← int_102.Sub.matrix_pullback_comp, PolynomialMatrixAction.comap_map_of_det_ne_zero (det_symmetric_power_ne_zero γ.det_ne_zero e)]
theorem mobius_preserves_coefficient_bound (γ : GL (Fin 2) K) :
    (𝔟.exists_polynomial_mobius_transform γ).exi_111 = 𝔟.exi_111 ∧ ((𝔟.exists_polynomial_mobius_transform γ).polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle) ∧ (𝔟.exists_polynomial_mobius_transform γ).coefficient_bound_of_algebraic_independence = 𝔟.coefficient_bound_of_algebraic_independence :=
  PolynomialMatrixAction.coefficient_bound_invariant fun e =>
    PolynomialMatrixAction.subspace_bound_of_trivial_kernel (PolynomialMatrixAction.invertible_matrix_map_bot (det_symmetric_power_ne_zero γ.det_ne_zero e)) _
theorem period_pair_map_eq (Λ : ThresholdIndexedPath K) (p : K × K) (hp : p ≠ 0) : (𝔟.pull Λ).exi_113 p = 𝔟.exi_113 (Λ.φ p.1, Λ.φ p.2) :=
  PolynomialMatrixAction.period_pair_map_eq 𝔟 Λ hp
theorem pull_invariants_and_degree (Λ : ThresholdIndexedPath K) :
    (𝔟.pull Λ).exi_111 = 𝔟.exi_111 ∧ ((𝔟.pull Λ).polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle) ∧ (𝔟.pull Λ).coefficient_bound_of_algebraic_independence = Λ.q * 𝔟.coefficient_bound_of_algebraic_independence :=
  ⟨PolynomialMatrixAction.pull_rank_eq 𝔟 Λ, PolynomialMatrixAction.pull_measure_principle_iff 𝔟 Λ, PolynomialMatrixAction.pull_invariants_and_degree 𝔟 Λ⟩
theorem pull_projective_point_eq (Λ : ThresholdIndexedPath K) (s : OnePoint K) (n : ℕ) :
    (𝔟.pull Λ).exists_glued_residue_data (projective_point_matrix s) n = Inv_100.pull Λ.q (𝔟.exists_glued_residue_data (projective_point_matrix (Λ.up 1 s))) n := by
  rw [PolynomialMatrixAction.pull_projective_point_eq 𝔟 Λ (by rw [det_projective_point_matrix]; exact one_ne_zero), PolynomialMatrixAction.frobenius_projective_matrix_apply]
end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
