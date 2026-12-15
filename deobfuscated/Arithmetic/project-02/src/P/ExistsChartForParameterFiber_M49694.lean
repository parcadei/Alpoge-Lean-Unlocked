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
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendsto_ratio_multiplier.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.exi_111]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl

def linear_coeff_of_derivation (q : ℕ) : M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)

theorem monotone_truncated_subspaces (q : ℕ) : Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [trunc_eq_of_coeff_vanish q e, ← trunc_mul_coefficient_matrix (e' := e + 1) (by simp), ← int_102.Sub.ring_map_comp_compatible]
    exact map_monomial_1 _ (map_polynomial_le_of_map_variable_le 𝔟.sat.mul fun j hj => by simp; omega)

theorem map_coefficients_le_linear_part (p : K[X]) (e q : ℕ) : (𝔟.b e).map (rectangular_polynomial_matrix p e q) ≤ linear_coeff_of_derivation 𝔟 q := by
  refine le_iSup_of_le (p.natDegree + e) ?_
  rw [← trunc_mul_coefficient_matrix le_rfl q, ← int_102.Sub.ring_map_comp_compatible]
  exact map_monomial_1 _ (map_polynomial_le_of_map_variable_le 𝔟.sat.mul fun j hj => by omega)

theorem multiplier_linear_coeff_eq_mul_minor (q : ℕ) : eta_100 (linear_coeff_of_derivation 𝔟 q) = q * 𝔟.exi_111 := by
  have h := (CompleteValuedLattice.tendsto_val_isup_of_monotone (L := M.Sub (Fin q)) (monotone_truncated_subspaces 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendsto_matrix_multiplier 𝔟 q)
  rw [ratio_multiplier_invariant (shift_kernel_eq_bot q e) (shift_kernel_eq_map_top q e) (𝔟.b (e + q)),
    (PolynomialComapCompatibility.polynomial_size_x_pow 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl

theorem linear_coeff_map_trunc {q q' : ℕ} (h : q ≤ q') : (linear_coeff_of_derivation 𝔟 q').map (trunc K q q') = linear_coeff_of_derivation 𝔟 q := by
  simp only [linear_coeff_of_derivation, map_isup, int_102.Sub.ring_map_comp_compatible, trunc_mul_trunc_1 h]

theorem map_monomial_le (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) :
    (linear_coeff_of_derivation 𝔟 q).map (rectangular_polynomial_matrix (r * X ^ i) q n) ≤ linear_coeff_of_derivation 𝔟 n := by
  simp only [linear_coeff_of_derivation, map_isup, int_102.Sub.ring_map_comp_compatible, coeff_matrix_mul_trunc r hn]
  exact iSup_le fun e => map_coefficients_le_linear_part 𝔟 _ e n

theorem map_coeff_matrix_le (r : K[X]) (q : ℕ) : (linear_coeff_of_derivation 𝔟 q).map (rectangular_polynomial_matrix r q q) ≤ linear_coeff_of_derivation 𝔟 q := by
  simpa using map_monomial_le 𝔟 r (i := 0) (le_refl q)

theorem map_coeff_matrix_pow (q i : ℕ) : (linear_coeff_of_derivation 𝔟 (q + i)).exi_108 (rectangular_polynomial_matrix (X ^ i) q (q + i)) = linear_coeff_of_derivation 𝔟 q := by
  refine (eq_of_rank_le (map_le_iff_le_comap_2.1 ?_) ?_).symm
  · simpa using map_monomial_le 𝔟 1 (le_refl (q + i))
  · have h := ratio_multiplier_invariant (shift_kernel_eq_bot i q) (shift_kernel_eq_map_top i q) (linear_coeff_of_derivation 𝔟 (q + i))
    rw [linear_coeff_map_trunc 𝔟 (Nat.le_add_left i q), multiplier_linear_coeff_eq_mul_minor, multiplier_linear_coeff_eq_mul_minor, Nat.cast_add] at h
    rw [multiplier_linear_coeff_eq_mul_minor]
    linarith

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem symmetric_power_matrix_inv (e : ℕ) : (symmetric_power_matrix g e)⁻¹ = symmetric_power_matrix g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← symmetric_power_matrix_mul, Matrix.mul_nonsing_inv g hg.isUnit, symmetric_power_matrix_one])

theorem comap_symmetric_power_eq_map_inv {e : ℕ} (A : M.Sub (Fin e)) : A.exi_108 (symmetric_power_matrix g e) = A.map (symmetric_power_matrix g⁻¹ e) := by
  rw [matrix_preimage_eq_map_inverse (det_symmetric_power_ne_zero hg e), symmetric_power_matrix_inv hg]

theorem saturated_symmetric_power_transform : Inv_100.IsSaturated_1 fun e => (𝔟.b e).exi_108 (symmetric_power_matrix g e) := by
  simp only [comap_symmetric_power_eq_map_inv hg]
  simpa using 𝔟.sat.exists_polynomial_mobius_transform (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹

def exists_chart_for_parameter_fiber : SaturatedSiegelFamilyData M := ⟨_, saturated_symmetric_power_transform 𝔟 hg⟩

theorem residue_coordinate_eq (q : ℕ) : 𝔟.exists_glued_residue_data g q = linear_coeff_of_derivation (exists_chart_for_parameter_fiber 𝔟 hg) q := rfl

theorem rank_invariant_under_transform : (exists_chart_for_parameter_fiber 𝔟 hg).exi_111 = 𝔟.exi_111 :=
  (coefficient_bound_invariant fun e => (subspace_bound_of_trivial_kernel (invertible_matrix_map_bot (det_symmetric_power_ne_zero hg e)) _).symm.trans
    (congrArg eta_100 (map_inverse_image_of_det_ne_zero (det_symmetric_power_ne_zero hg e) _))).1

theorem rank_glued_eq_mul (q : ℕ) : eta_100 (𝔟.exists_glued_residue_data g q) = q * 𝔟.exi_111 := by rw [residue_coordinate_eq 𝔟 hg, multiplier_linear_coeff_eq_mul_minor, rank_invariant_under_transform]

theorem map_induced_rectangular_matrix (q : ℕ) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (induced_rectangular_matrix g q e) = (A.exi_108 (symmetric_power_matrix g e)).map (trunc K q e) := by
  rw [matrix_preimage_eq_map_inverse (det_symmetric_power_ne_zero hg e), int_102.Sub.ring_map_comp_compatible, induced_rectangular_matrix]

omit hg in
theorem symmetric_power_truncation_identity (e : ℕ) : binary_monomial_row (matrix_coordinate_pair g) e * symmetric_power_matrix g e = g.det ^ (e - 1) • (exists_geometric_bound_of_generators K 1 0 * trunc K 1 e) := by
  rw [binary_monomial_row_mul_symmetric_power]
  ext _ j
  have h₀ : g 0 0 * -g 0 1 + g 0 1 * g 0 0 = 0 := by ring
  have h₁ : g 1 0 * -g 0 1 + g 1 1 * g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [binary_monomial_row, matrix_coordinate_pair, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, exists_geometric_bound_of_generators, trunc]
  rcases eq_or_ne (j : ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]

theorem matrix_coordinate_fiber_eq : (𝔟.exists_glued_residue_data g 1).map (exists_geometric_bound_of_generators K 1 0) = 𝔟.exi_113 (matrix_coordinate_pair g) := by
  rw [SaturatedSiegelFamilyData.exists_glued_residue_data, map_isup]
  refine iSup_congr fun e => ?_
  rw [int_102.Sub.ring_map_comp_compatible, ← map_unit_smul (hg.isUnit.pow (e - 1)), ← symmetric_power_truncation_identity, ← int_102.Sub.ring_map_comp_compatible,
    map_inverse_image_of_det_ne_zero (det_symmetric_power_ne_zero hg e)]

omit hg in
theorem map_le_of_entrywise_le {m n : ℕ} (t : Matrix (Fin m) (Fin n) K) (S : M.Sub Unit) :
    (deriv_eq_sum_of_weighted_sum fun _ => S).map t ≤ deriv_eq_sum_of_weighted_sum fun _ => S := by
  have h : ∀ n, (deriv_eq_sum_of_weighted_sum fun _ : Fin n => S) = S.pow (Fin n) := fun n =>
    ext_apply_of_mem fun x => (mem_coordinate_product_iff _ x).trans aeval_mem_submodule_pow.symm
  rw [h, h]
  exact map_pow_le_pow_1 t S

theorem glue_const (S : M.Sub Unit) (q : ℕ) : (SaturatedSiegelFamilyData.const S).exists_glued_residue_data g q = deriv_eq_sum_of_weighted_sum fun _ => S := by
  refine eq_of_rank_le (iSup_le fun e => ?_) ?_
  · rw [← map_induced_rectangular_matrix hg]
    exact map_le_of_entrywise_le _ S
  · simp [rank_direct_sum_eq_sum, rank_glued_eq_mul _ hg, SaturatedSiegelFamilyData.const_rank_eq]

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
