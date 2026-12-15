module

public import P.ExistsEvalGrowthLipschitz_M36315

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone
variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι]
theorem projective_point_matrix_coe (a : K) : weighted_atlas_transform.projective_point_matrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem projective_point_det_ne_zero (a : K) : (weighted_atlas_transform.projective_point_matrix (a : OnePoint K)).det ≠ 0 := by
  simp [projective_point_matrix_coe, Matrix.det_fin_two_of]
theorem pairwise_projective_cross_products_ne_1 {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    weighted_atlas_transform.projective_point_matrix (c v : OnePoint K) 0 0 * weighted_atlas_transform.projective_point_matrix (c w : OnePoint K) 0 1 ≠
      weighted_atlas_transform.projective_point_matrix (c v : OnePoint K) 0 1 * weighted_atlas_transform.projective_point_matrix (c w : OnePoint K) 0 0 := fun v w hvw heq =>
  hvw (h (by simpa [projective_point_matrix_coe] using heq : c w = c v).symm)
theorem subspace_filtration_bound (U : M.Sub Unit) : weighted_atlas_transform.is_bounded_integral_filtration (Mri_100.algebraic_independent_of_adjoin_eq_top U : M.F) 1 := by
  refine ⟨fun a => ?_, Mri_100.step_eq_top_of_nonpos _ (by norm_num),
    Mri_100.step_eq_bot_of_one_lt _ (by norm_num)⟩
  have h0 : a ≤ 0 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 0 := by rw [Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  have h1 : a ≤ 1 ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Mri_100.single_step_apply, h0, h1]
def weighted_transform_data_1 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) :
    weighted_atlas_transform.Data_1 M k where
  g v := weighted_atlas_transform.projective_point_matrix (c v : OnePoint K)
  det v := projective_point_det_ne_zero (c v)
  exists_uniform_weight_relation := pairwise_projective_cross_products_ne_1 h
  z v := Mri_100.algebraic_independent_of_adjoin_eq_top (U v)
  R _ := 1
  int v := subspace_filtration_bound (U v)
def indexed_filtration_subspace (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit :=
  z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def paired_integral_term (hM : M.paired_integrals_eq_diagonal = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι)
    (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((weighted_transform_data_1 (ν ∘ σ) h fun v => indexed_filtration_subspace ϑ r (z (σ v)) v).h hM).exi_113 (s, 1)).represents_ultralimit_scalar_action (-(r * ϑ))
  else 0
open Classical in
def weighted_moment (hM : M.paired_integrals_eq_diagonal = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) :
    ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((weighted_transform_data_1 (ν ∘ σ) h fun v => indexed_filtration_subspace ϑ r (z (σ v)) v).h hM).coefficient_bound_of_algebraic_independence
  else 0

end Ari_102.PrimeLocalAnalysis
