module

public import P.ExistsChartForParameterFiber_M49694
public import P.ExistsCommonCoordinateIndexing_M59150

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace weighted_atlas_transform
namespace PolynomialMatrixAction
open int_102.Sub Fin_101
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : Fin_101.{0} K} (𝔟 : SaturatedSiegelFamilyData M) (Λ : ThresholdIndexedPath K)

theorem pull_rank_eq_sum (e : ℕ) : eta_100 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, eta_100 (𝔟.b (sum_nat_abs_coeff_le Λ.q r e)) := pull_multiplier_eq_sum Λ.q_pos 𝔟.b e

theorem pullback_weight_eq_difference (e : ℕ) :
    eta_100 ((𝔟.pull Λ).b (e + 1)) - eta_100 ((𝔟.pull Λ).b e) = eta_100 (𝔟.b (e / Λ.q + 1)) - eta_100 (𝔟.b (e / Λ.q)) := by
  rw [pull_rank_eq_sum, pull_rank_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (residue_count_succ Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(residue_count_succ Λ.q_pos r e).2 hr, sub_self]

theorem pull_rank_eq : (𝔟.pull Λ).exi_111 = 𝔟.exi_111 := by
  simp only [SaturatedSiegelFamilyData.exi_111, pullback_weight_eq_difference]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => eta_100 (𝔟.b (m + 1)) - eta_100 (𝔟.b m)

theorem rank_defect_formula (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).exi_111 - eta_100 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.exi_111 - eta_100 (𝔟.b m)) := by
  rw [pull_rank_eq, pull_rank_eq_sum, Finset.sum_congr rfl fun r _ => by rw [product_coordinate_bounds r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pull_measure_principle_iff : (𝔟.pull Λ).polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← rank_defect_formula]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).rank_difference_bound (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (rank_defect_formula 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pull_invariants_and_degree : (𝔟.pull Λ).coefficient_bound_of_algebraic_independence = Λ.q * 𝔟.coefficient_bound_of_algebraic_independence := by
  by_cases h : 𝔟.polynomial_measure_principle
  · have h' := ((pull_measure_principle_iff 𝔟 Λ).2 h).tendsto_of_controlled_product.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (rank_defect_formula 𝔟 Λ)) (h.tendsto_of_controlled_product.const_mul _)
  · rw [SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence, SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_measure_principle_iff 𝔟 Λ).1 h), mul_zero]

theorem binary_monomial_row_frobenius (p : K × K) (e : ℕ) (r : Fin Λ.q) : (binary_monomial_row p e).submatrix id (exists_common_coordinate_indexing e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1))) • binary_monomial_row (Λ.φ p.1, Λ.φ p.2) (sum_nat_abs_coeff_le Λ.q r e) := by
  ext _ j
  have h := (lt_residue_count_iff r.2).1 (show sum_nat_abs_coeff_le Λ.q r e - 1 < sum_nat_abs_coeff_le Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, sum_nat_abs_coeff_le Λ.q r e - 1 = j + d := ⟨sum_nat_abs_coeff_le Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, binary_monomial_row, exists_common_coordinate_indexing, Matrix.smul_apply, Λ.residue_field_map_factorization_1, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem period_pair_map_eq {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).exi_113 p = 𝔟.exi_113 (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_rank_le (iSup_le fun e => ?_) ?_
  · refine (congrArg (int_102.Sub.map _) (pull_eq_reindexed_family 𝔟.b e)).trans_le
      (map_assemble_le (common_coordinate_indexing_injective Λ.q_pos e) fun r => ?_)
    rw [binary_monomial_row_frobenius]
    exact (map_smul_le _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (binary_monomial_row (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp, SaturatedSiegelFamilyData.fiber_rank_eq _ (map_pair_ne_zero Λ hp), pull_rank_eq]

theorem matrix_row_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrix_row_polynomial g i ^ Λ.q = expand K Λ.q (matrix_row_polynomial (g.map Λ.φ) i) :=
  affine_pow_eq_expand Λ (g i 0) (g i 1)

theorem truncation_row_product_coeff (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symmetric_power_matrix g (Λ.q * m)).submatrix (exists_common_coordinate_indexing n r') (exists_common_coordinate_indexing _ r) =
      (matrix_row_polynomial g 0 ^ (r : ℕ) * matrix_row_polynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (sum_nat_abs_coeff_le Λ.q r' n) (sum_nat_abs_coeff_le Λ.q r (Λ.q * m)) * symmetric_power_matrix (g.map Λ.φ) (sum_nat_abs_coeff_le Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [matrix_row_power_expansion, matrix_row_power_expansion]
  refine coefficient_submatrix_of_expand (f := fun j => matrix_row_polynomial g 0 ^ (exists_common_coordinate_indexing _ r j : ℕ) * matrix_row_polynomial g 1 ^ (Λ.q * m - 1 - exists_common_coordinate_indexing _ r j))
    (row_product_nat_degree_lt g r) (fun j => ?_) n r'
  have hm := product_coordinate_bounds r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : sum_nat_abs_coeff_le Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [exists_common_coordinate_indexing, h₁, h₂, map_mul, _root_.map_pow, ← matrix_row_pow_eq_expand, ← pow_mul, pow_add]
  ring

theorem pull_projective_point_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).exists_glued_residue_data g n = Inv_100.pull Λ.q (𝔟.exists_glued_residue_data (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine eq_of_rank_le (iSup_le fun e => ?_) ?_
  · refine (monotone_truncated_subspaces (exists_chart_for_parameter_fiber _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (int_102.Sub.map _) (comap_symmetric_power_eq_map_inv hg _)).trans (int_102.Sub.ring_map_comp_compatible _ _ _)).trans_le ?_
    refine map_pull_le_pull_1 Λ.q_pos fun r' r => ?_
    rw [truncation_row_product_coeff, ← Matrix.inv_eq_left_inv hinv]
    refine (map_smul_le _ _ _).trans ?_
    rw [← int_102.Sub.ring_map_comp_compatible, ← comap_symmetric_power_eq_map_inv hg']
    exact le_iSup (fun e => ((𝔟.b e).exi_108 (symmetric_power_matrix (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [pull_multiplier_eq_sum Λ.q_pos, rank_glued_eq_mul _ hg, rank_glued_eq_mul _ hg', pull_rank_eq, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_exp_sub_telescope Λ.q_pos, le_refl]

theorem frobenius_projective_matrix_apply (s : OnePoint K) : projective_point_matrix (Λ.up 1 s) = (projective_point_matrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [projective_point_matrix, ThresholdIndexedPath.up]

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
