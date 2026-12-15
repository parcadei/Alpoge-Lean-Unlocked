module
public import P.LogQuadraticBound_M64423
public import P.PolynomialExpressionBoundMapOfMonomial_M22454

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M)

theorem coefficient_bound_invariant {N : Fin_101.{0} K} {𝔞 : SaturatedSiegelFamilyData N} {𝔟 : SaturatedSiegelFamilyData M} (h : ∀ e, eta_100 (𝔞.b e) = eta_100 (𝔟.b e)) :
    𝔞.exi_111 = 𝔟.exi_111 ∧ (𝔞.polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle) ∧ 𝔞.coefficient_bound_of_algebraic_independence = 𝔟.coefficient_bound_of_algebraic_independence := by
  simp only [SaturatedSiegelFamilyData.polynomial_measure_principle, SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence, SaturatedSiegelFamilyData.exi_111, h, and_self]

theorem tendsto_matrix_multiplier (q : ℕ) : Tendsto (fun e => eta_100 (𝔟.b (e + q)) - eta_100 (𝔟.b e)) atTop (𝓝 (q * 𝔟.exi_111)) := by
  have h := tendsto_finsetSum (Finset.range q) fun i _ => 𝔟.tendsto_ratio_multiplier.comp (Filter.tendsto_add_atTop_nat i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.congr fun e => Finset.sum_range_sub (fun i => eta_100 (𝔟.b (e + i))) q

def linear_coeff_of_derivation (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
theorem monotone_truncated_subspaces (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) := by
  intro e e' h
  have hp : (1 : K[X]).natDegree + e ≤ e' := by simpa using h
  calc (𝔟.b e).map (trunc K q e) = ((𝔟.b e).map (rectangular_polynomial_matrix 1 e e')).map (trunc K q e') := by
        rw [int_102.Sub.ring_map_comp_compatible, trunc_mul_coefficient_matrix hp, trunc_eq_of_coeff_vanish]
    _ ≤ _ := int_102.Sub.map_monomial_1 _ (map_polynomial_le_of_map_variable_le (divisor_degree_bound_of_saturated 𝔟.sat) fun j hj => by simp; omega)
theorem map_coefficients_le_linear_part (p : K[X]) (e q : ℕ) : (𝔟.b e).map (rectangular_polynomial_matrix p e q) ≤ linear_coeff_of_derivation 𝔟 q := by
  rw [← trunc_mul_coefficient_matrix (le_refl (p.natDegree + e)) q, ← int_102.Sub.ring_map_comp_compatible]
  exact (int_102.Sub.map_monomial_1 _ (map_polynomial_le_of_map_variable_le (divisor_degree_bound_of_saturated 𝔟.sat) fun j hj => by omega)).trans
    (le_iSup (fun e => (𝔟.b e).map (trunc K q e)) _)

theorem multiplier_linear_coeff_eq_mul_minor (q : ℕ) : eta_100 (linear_coeff_of_derivation 𝔟 q) = q * 𝔟.exi_111 := by
  have h := (CompleteValuedLattice.tendsto_val_isup_of_monotone (monotone_truncated_subspaces 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique h ((tendsto_matrix_multiplier 𝔟 q).congr fun e => ?_)
  rw [ratio_multiplier_invariant (shift_kernel_eq_bot q e) (shift_kernel_eq_map_top q e) (𝔟.b (e + q)),
    (PolynomialComapCompatibility.polynomial_size_x_pow 𝔟.sat q).comap_eq e _ rfl]
  exact add_sub_cancel_right _ _
theorem linear_coeff_map_trunc {q q' : ℕ} (h : q ≤ q') : (linear_coeff_of_derivation 𝔟 q').map (trunc K q q') = linear_coeff_of_derivation 𝔟 q := by
  simp only [linear_coeff_of_derivation, Fin_101.map_isup, int_102.Sub.ring_map_comp_compatible, trunc_mul_trunc_1 h]
theorem map_monomial_le (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (linear_coeff_of_derivation 𝔟 q).map (rectangular_polynomial_matrix (r * X ^ i) q n) ≤ linear_coeff_of_derivation 𝔟 n := by
  simp only [linear_coeff_of_derivation, Fin_101.map_isup, int_102.Sub.ring_map_comp_compatible, coeff_matrix_mul_trunc r hn]
  exact iSup_le fun e => map_coefficients_le_linear_part 𝔟 _ e n
theorem map_coeff_matrix_le (r : K[X]) (q : ℕ) : (linear_coeff_of_derivation 𝔟 q).map (rectangular_polynomial_matrix r q q) ≤ linear_coeff_of_derivation 𝔟 q := by
  simpa using map_monomial_le 𝔟 r (i := 0) (q := q) (n := q) (by omega)

theorem map_coeff_matrix_pow (q i : ℕ) : (linear_coeff_of_derivation 𝔟 (q + i)).exi_108 (rectangular_polynomial_matrix (X ^ i) q (q + i)) = linear_coeff_of_derivation 𝔟 q := by
  have hle : linear_coeff_of_derivation 𝔟 q ≤ (linear_coeff_of_derivation 𝔟 (q + i)).exi_108 (rectangular_polynomial_matrix (X ^ i) q (q + i)) :=
    int_102.Sub.map_le_iff_le_comap_2.1 (by simpa using map_monomial_le 𝔟 1 (i := i) (q := q) le_rfl)
  refine (eq_of_rank_le hle ?_).symm
  have h := ratio_multiplier_invariant (shift_kernel_eq_bot i q) (shift_kernel_eq_map_top i q) (linear_coeff_of_derivation 𝔟 (q + i))
  rw [linear_coeff_map_trunc 𝔟 (Nat.le_add_left i q)] at h
  push_cast [multiplier_linear_coeff_eq_mul_minor] at h ⊢
  linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
theorem symmetric_power_matrix_inv (e : ℕ) : (symmetric_power_matrix g e)⁻¹ = symmetric_power_matrix g⁻¹ e :=
  Matrix.inv_eq_left_inv <| by
    rw [← symmetric_power_matrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg), symmetric_power_matrix_one]
theorem comap_symmetric_power_eq_map_inv {e : ℕ} (A : M.Sub (Fin e)) : A.exi_108 (symmetric_power_matrix g e) = A.map (symmetric_power_matrix g⁻¹ e) := by
  rw [matrix_preimage_eq_map_inverse (det_symmetric_power_ne_zero hg e), symmetric_power_matrix_inv hg]
theorem saturated_symmetric_power_transform : Inv_100.IsSaturated_1 fun e => (𝔟.b e).exi_108 (symmetric_power_matrix g e) := by
  simp only [comap_symmetric_power_eq_map_inv hg]
  exact 𝔟.sat.exists_polynomial_mobius_transform (Matrix.GeneralLinearGroup.mkOfDetNeZero g⁻¹ (by simpa using hg))

def exists_chart_for_parameter_fiber : SaturatedSiegelFamilyData M := ⟨_, saturated_symmetric_power_transform 𝔟 hg⟩
theorem residue_coordinate_eq (q : ℕ) : 𝔟.exists_glued_residue_data g q = linear_coeff_of_derivation (exists_chart_for_parameter_fiber 𝔟 hg) q := rfl
private theorem fiber_rank_eq_1 (e : ℕ) : eta_100 ((exists_chart_for_parameter_fiber 𝔟 hg).b e) = eta_100 (𝔟.b e) := by
  rw [show (exists_chart_for_parameter_fiber 𝔟 hg).b e = _ from comap_symmetric_power_eq_map_inv hg (𝔟.b e)]
  exact subspace_bound_of_trivial_kernel (invertible_matrix_map_bot (det_symmetric_power_ne_zero (by simpa using hg) e)) _
theorem rank_invariant_under_transform : (exists_chart_for_parameter_fiber 𝔟 hg).exi_111 = 𝔟.exi_111 := (coefficient_bound_invariant (fiber_rank_eq_1 𝔟 hg)).1
theorem rank_glued_eq_mul (q : ℕ) : eta_100 (𝔟.exists_glued_residue_data g q) = q * 𝔟.exi_111 := by
  rw [residue_coordinate_eq 𝔟 hg, multiplier_linear_coeff_eq_mul_minor, rank_invariant_under_transform]
theorem map_induced_rectangular_matrix (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (induced_rectangular_matrix g q e) = (A.exi_108 (symmetric_power_matrix g e)).map (trunc K q e) := by
  rw [comap_symmetric_power_eq_map_inv hg, int_102.Sub.ring_map_comp_compatible, ← symmetric_power_matrix_inv hg]
  rfl
omit hg in
private theorem symmetric_power_matrix_det_identity (c : K) (e : ℕ) :
    binary_monomial_row (c • matrix_coordinate_pair g) e * symmetric_power_matrix g e = (c * g.det) ^ (e - 1) • (exists_geometric_bound_of_generators K 1 0 * trunc K 1 e) := by
  rw [binary_monomial_row_mul_symmetric_power]
  ext _ i
  rcases i with ⟨_ | i, hi⟩ <;> simp [binary_monomial_row, exists_geometric_bound_of_generators, trunc, Matrix.mul_apply, matrix_coordinate_pair, Matrix.det_fin_two]
  · ring
  · left
    ring
omit hg in
theorem symmetric_power_truncation_identity (e : ℕ) : binary_monomial_row (matrix_coordinate_pair g) e * symmetric_power_matrix g e = g.det ^ (e - 1) • (exists_geometric_bound_of_generators K 1 0 * trunc K 1 e) := by
  simpa using symmetric_power_matrix_det_identity (g := g) 1 e
theorem matrix_coordinate_fiber_eq : (𝔟.exists_glued_residue_data g 1).map (exists_geometric_bound_of_generators K 1 0) = 𝔟.exi_113 (matrix_coordinate_pair g) := by
  rw [← 𝔟.polynomial_criterion_smul _ (inv_ne_zero hg)]
  simp only [SaturatedSiegelFamilyData.exists_glued_residue_data, SaturatedSiegelFamilyData.exi_113, Fin_101.map_isup, int_102.Sub.ring_map_comp_compatible, comap_symmetric_power_eq_map_inv hg]
  refine iSup_congr fun e => congrArg (fun t => (𝔟.b e).map t) ?_
  have h := symmetric_power_matrix_det_identity (g := g) g.det⁻¹ e
  rw [inv_mul_cancel₀ hg, one_pow, one_smul] at h
  rw [← symmetric_power_matrix_inv hg, ← Matrix.mul_assoc, ← h,
    Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (det_symmetric_power_ne_zero hg e))]
omit hg in
theorem map_le_of_entrywise_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (deriv_eq_sum_of_weighted_sum fun _ => S).map t ≤ deriv_eq_sum_of_weighted_sum fun _ => S := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  refine (mem_coordinate_product_iff _ _).2 fun j => ?_
  convert Submodule.sum_mem (t := .univ) _ fun i _ =>
    Submodule.smul_mem _ (t j i) ((mem_coordinate_product_iff _ _).1 hx i) using 1
  ext
  simp [binary_map_apply_eq_sum]
theorem glue_const (S : M.Sub Unit) (q : ℕ) : (SaturatedSiegelFamilyData.const S).exists_glued_residue_data g q = deriv_eq_sum_of_weighted_sum fun _ => S := by
  have hle : (SaturatedSiegelFamilyData.const S).exists_glued_residue_data g q ≤ deriv_eq_sum_of_weighted_sum fun _ => S := iSup_le fun e =>
    (int_102.Sub.map_monomial_1 _ (by rw [comap_symmetric_power_eq_map_inv hg]; exact map_le_of_entrywise_le _ _)).trans (map_le_of_entrywise_le _ _)
  refine eq_of_rank_le hle ?_
  simp [rank_glued_eq_mul _ hg, rank_direct_sum_eq_sum, SaturatedSiegelFamilyData.const_rank_eq]

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
