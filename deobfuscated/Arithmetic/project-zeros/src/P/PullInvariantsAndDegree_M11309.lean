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

theorem pull_rank_eq_sum (e : ℕ) : eta_100 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, eta_100 (𝔟.b (sum_nat_abs_coeff_le Λ.q r e)) :=
  pull_multiplier_eq_sum Λ.q_pos 𝔟.b e

theorem pullback_weight_eq_difference (e : ℕ) :
    eta_100 ((𝔟.pull Λ).b (e + 1)) - eta_100 ((𝔟.pull Λ).b e) = eta_100 (𝔟.b (e / Λ.q + 1)) - eta_100 (𝔟.b (e / Λ.q)) := by
  rw [pull_rank_eq_sum, pull_rank_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (residue_count_succ Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(residue_count_succ Λ.q_pos r e).2 hr, sub_self]

theorem pull_rank_eq : (𝔟.pull Λ).exi_111 = 𝔟.exi_111 := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold SaturatedSiegelFamilyData.exi_111
  simp only [pullback_weight_eq_difference]
  exact hs.iSup_comp fun m => eta_100 (𝔟.b (m + 1)) - eta_100 (𝔟.b m)

theorem rank_defect_formula (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).exi_111 - eta_100 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.exi_111 - eta_100 (𝔟.b m)) := by
  rw [pull_rank_eq, pull_rank_eq_sum, Finset.sum_congr rfl fun r _ => by rw [product_coordinate_bounds r.2 m]]
  simp
  ring

theorem pull_measure_principle_iff : (𝔟.pull Λ).polynomial_measure_principle ↔ 𝔟.polynomial_measure_principle := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← rank_defect_formula]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).rank_difference_bound (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (rank_defect_formula 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem pull_invariants_and_degree : (𝔟.pull Λ).coefficient_bound_of_algebraic_independence = Λ.q * 𝔟.coefficient_bound_of_algebraic_independence := by
  by_cases h : 𝔟.polynomial_measure_principle
  · exact tendsto_nhds_unique ((((pull_measure_principle_iff 𝔟 Λ).2 h).tendsto_of_controlled_product.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (rank_defect_formula 𝔟 Λ))
      (h.tendsto_of_controlled_product.const_mul _)
  · unfold SaturatedSiegelFamilyData.coefficient_bound_of_algebraic_independence
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pull_measure_principle_iff 𝔟 Λ).1 h), mul_zero]

theorem binary_monomial_row_frobenius (p : K × K) (e : ℕ) (r : Fin Λ.q) : (binary_monomial_row p e).submatrix id (exists_common_coordinate_indexing e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1))) • binary_monomial_row (Λ.φ p.1, Λ.φ p.2) (sum_nat_abs_coeff_le Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < sum_nat_abs_coeff_le Λ.q r e := j.2
  have hlast : Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1) + r < e := (lt_residue_count_iff r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1)) + Λ.q * (sum_nat_abs_coeff_le Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, binary_monomial_row, exists_common_coordinate_indexing, Matrix.smul_apply, smul_eq_mul, Λ.residue_field_map_factorization_1]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem period_pair_map_eq {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).exi_113 p = 𝔟.exi_113 (Λ.φ p.1, Λ.φ p.2) := by
  refine eq_of_rank_le ?_ (le_of_eq (by rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp, SaturatedSiegelFamilyData.fiber_rank_eq _ (map_pair_ne_zero Λ hp), pull_rank_eq]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from pull_eq_reindexed_family 𝔟.b e]
  refine map_assemble_le (common_coordinate_indexing_injective Λ.q_pos e) fun r => ?_
  rw [binary_monomial_row_frobenius]
  exact (int_102.Sub.map_smul_le _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem matrix_row_pow_eq_expand (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : matrix_row_polynomial g i ^ Λ.q = expand K Λ.q (matrix_row_polynomial (g.map Λ.φ) i) := by
  simpa [matrix_row_polynomial] using affine_pow_eq_expand Λ _ _

theorem truncation_row_product_coeff (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symmetric_power_matrix g (Λ.q * m)).submatrix (exists_common_coordinate_indexing n r') (exists_common_coordinate_indexing _ r) =
      (matrix_row_polynomial g 0 ^ (r : ℕ) * matrix_row_polynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (sum_nat_abs_coeff_le Λ.q r' n) (sum_nat_abs_coeff_le Λ.q r (Λ.q * m)) * symmetric_power_matrix (g.map Λ.φ) (sum_nat_abs_coeff_le Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : sum_nat_abs_coeff_le Λ.q r (Λ.q * m) = m := product_coordinate_bounds r.2 m
  have exists_weighted_homogeneous_monic_relation : (matrix_row_polynomial g 0 ^ (r : ℕ) * matrix_row_polynomial g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (nat_degree_linear_factor_le_one ..))
      (natDegree_pow_le_of_le _ (nat_degree_linear_factor_le_one ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (sum_nat_abs_coeff_le Λ.q r (Λ.q * m)),
      matrix_row_polynomial g 0 ^ (Λ.q * (j : ℕ) + r) * matrix_row_polynomial g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (matrix_row_polynomial g 0 ^ (r : ℕ) * matrix_row_polynomial g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (matrix_row_polynomial (g.map Λ.φ) 0 ^ (j : ℕ) * matrix_row_polynomial (g.map Λ.φ) 1 ^ (sum_nat_abs_coeff_le Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : sum_nat_abs_coeff_le Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← matrix_row_pow_eq_expand]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [matrix_row_power_expansion, matrix_row_power_expansion]
  exact coefficient_submatrix_of_expand exists_weighted_homogeneous_monic_relation hf n r'

theorem pull_projective_point_eq {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).exists_glued_residue_data g n = Inv_100.pull Λ.q (𝔟.exists_glued_residue_data (g.map Λ.φ)) n := by
  have h_ne_zero_1036 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine eq_of_rank_le ?_ (le_of_eq ?_)
  · rw [pull_eq_reindexed_family]
    refine iSup_le fun e => ?_
    refine le_trans (monotone_truncated_subspaces (exists_chart_for_parameter_fiber (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).exi_108 (symmetric_power_matrix g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [comap_symmetric_power_eq_map_inv hg, int_102.Sub.ring_map_comp_compatible, show (𝔟.pull Λ).b (Λ.q * e) = _ from pull_eq_reindexed_family 𝔟.b _]
    refine map_assemble_le (common_coordinate_indexing_injective Λ.q_pos _) fun r => ?_
    refine map_le_assemble_subobjects (exists_common_coordinate_indexing n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, truncation_row_product_coeff]
    refine (int_102.Sub.map_smul_le _ _ _).trans (le_iSup_of_le (sum_nat_abs_coeff_le Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [comap_symmetric_power_eq_map_inv h_ne_zero_1036, int_102.Sub.ring_map_comp_compatible, hinv]
  · rw [pull_multiplier_eq_sum Λ.q_pos, rank_glued_eq_mul _ hg, pull_rank_eq]
    simp only [rank_glued_eq_mul 𝔟 h_ne_zero_1036, ← Finset.sum_mul, ← Nat.cast_sum, sum_exp_sub_telescope Λ.q_pos]

theorem frobenius_projective_matrix_apply (s : OnePoint K) : projective_point_matrix (Λ.up 1 s) = (projective_point_matrix s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projective_point_matrix, ThresholdIndexedPath.up]

end PolynomialMatrixAction
end weighted_atlas_transform
end Ari_102
