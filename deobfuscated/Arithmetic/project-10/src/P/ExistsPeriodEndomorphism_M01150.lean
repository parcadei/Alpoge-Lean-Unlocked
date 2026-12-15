module

public import P.ExistsBoundedIndexSpanningFamily_M22145
public import P.PrimeIdealExtensionStep_M57646
public import P.ExistsEqOfMixedMoments_M78848
import P.MemCoordinateProductIff_M53674
import P.MemCoordinateProductIff_M17767
import P.MatrixActionMemOfMapsLe_M48381

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
  [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem cast_int_matrix_block_diagonal_1 (t : J → Matrix κ ι ℤ) :
    cast_int_matrix ℚ (blockDiagonal t) = blockDiagonal fun j => cast_int_matrix ℚ (t j) := blockDiagonal_map t _ Int.cast_zero

theorem block_diagonal_density_sum {S : J → A.M.Sub ι} (hS : ∀ j, A.GeneratedSublattice (S j)) (t : J → Matrix κ ι ℤ) :
    d.compact_chart_density_gluing (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.compact_chart_density_gluing (S j) (t j) := by
  have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (blockDiagonal t) (int_102.Sub.wei_100 S) = int_102.Sub.wei_100 fun j => prime_degree_bounds_map_cast_int_matrix (t j) (S j) := by
    rw [prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_block_diagonal_1, map_product_block_diagonal]
  have exists_det_difference_representation : local_bound_matrix_image (blockDiagonal t) (int_102.Sub.wei_100 S) = int_102.Sub.wei_100 fun j => local_bound_matrix_image (t j) (S j) := by
    rw [local_bound_matrix_image, cast_int_matrix_block_diagonal_1, ← weighted_product_bot, product_coordinate_matrix_bounds, ← weighted_product_inf]
  have prime_subspace_weight : ∀ ℓ, A.prime_subspace_weight ℓ (blockDiagonal t) (int_102.Sub.wei_100 S) = ∑ j, A.prime_subspace_weight ℓ (t j) (S j) := fun ℓ => by
    rw [DenseRationalPlaceSystem.prime_subspace_weight, show int_102.Sub.map _ _ = _ from h_loc_2541, weighted_product_comparison_1, weighted_product_comparison_1, map_product_block_diagonal, RelativeSubmoduleMeasure.rel_product_eq_sum]
    exact ENNReal.toReal_sum fun j _ => prime_bound_sum_ne_top ℓ (d.summable _ _ (hS j))
  have tau : A.local_component_lifting (blockDiagonal t) (int_102.Sub.wei_100 S) = ∑ j, A.local_component_lifting (t j) (S j) := by
    simp only [DenseRationalPlaceSystem.local_component_lifting, prime_subspace_weight, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun j _ => summable_log_prime_matrix_measure (d.summable _ _ (hS j))
  rw [SubspaceDegree.compact_chart_density_gluing, h_loc_2541, exists_det_difference_representation, tau, d.degree_product_eq_sum hS, d.degree_product_eq_sum fun j => generated_sublattice_map_3 _ (hS j),
    d.degree_product_eq_sum fun j => generated_sublattice_map_2 _ (hS j)]
  simp only [SubspaceDegree.compact_chart_density_gluing, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem rational_matrix_weight_block_diagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.GeneratedSublattice (S j)) (t : J → Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.rational_matrix_weight_1 (S j) (t j) := by
  let N : ℤ := rational_matrix_denominator (blockDiagonal t)
  have hN₀ : N ≠ 0 := Int.natCast_ne_zero.2 (matrix_denominator_pos _).ne'
  let t' : J → Matrix κ ι ℤ := fun j => of fun k i => clear_matrix_denominators (blockDiagonal t) (k, j) (i, j)
  have cast : ∀ j, cast_int_matrix ℚ (t' j) = (N : ℚ) • t j := fun j => by
    ext k i
    simpa [N, t'] using congrFun (congrFun (cast_clear_denominators (blockDiagonal t)) (k, j)) (i, j)
  rw [d.matrix_log_clear_denominators (generated_sublattice_weighted_product_1 hS) hN₀ (t' := blockDiagonal t')
    (by rw [cast_int_matrix_block_diagonal_1, ← blockDiagonal_smul]; exact congrArg _ (funext cast)), block_diagonal_density_sum d hS,
    map_product_block_diagonal, Fin_101.product_dimension_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (d.matrix_log_clear_denominators (hS j) hN₀ (cast j)).symm

variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem scaled_columns_weight_le (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit} (hU : A.GeneratedSublattice U)
    {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : rational_matrix_height_bound t (q / c : ℚ)) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - Fin_101.eta_100 U) * Real.log c + Fin_101.eta_100 U * Real.log q +
      d.rational_matrix_weight_1 S₀ t - d.finite_support_mul_log_norm S₀ t U + 3 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + 1) := by
  have e : fromCols (c • t) (q • (1 : Matrix Unit Unit ℚ)) = c • fromCols t ((q / c) • 1) := by
    ext k (i | i) <;> simp [mul_div_cancel₀ _ hc.ne']
  have top : (is_big_o_finset_sum S₀ U).map (fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ))) = ⊤ := by
    rw [map_sum_index_from_cols, ht, top_sup_eq]
  have h := (abs_le.1 (d.abs_log_norm_sub_le h₀ ht hU (div_pos hq hc) hn)).2
  have hc' : (0 : ℝ) < c := Rat.cast_pos.2 hc
  rw [Rat.cast_div, Real.log_div (Rat.cast_pos.2 hq).ne' hc'.ne'] at h
  rw [e, d.rational_weight_bound (generated_sublattice_combine h₀ hU) _ hc.ne', top, show Fin_101.eta_100 (⊤ : A.M.Sub Unit) = 1 from A.mass,
    abs_of_pos hc']
  linarith

theorem generated_sublattice_matrix_estimate {Γ : A.M.Sub ι'} (hΓ : A.GeneratedSublattice Γ) (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤)
    {U : J → A.M.Sub Unit} (hU : ∀ j, A.GeneratedSublattice (U j)) {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ}
    (hc : ∀ j, c j ≠ 0) (hg : ∀ j, rational_matrix_height_bound (g j) 1) (is_unit_of_matrix_base_change : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (fromCols r (q • 1)) ≤ ∑ j, d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * scaled_observable_preserves_invariant_tensors ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  have hS := generated_sublattice_combine hΓ (generated_sublattice_product hU)
  let B : J → Matrix (ι ⊕ Unit) (ι' ⊕ J) ℚ := fun j => fromBlocks (g j) 0 0 (reindex_matrix ℚ fun _ => j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := of fun p => B p.2 p.1
  let T : J → Matrix Unit (ι ⊕ Unit) ℚ := fun j => fromCols (c j • t) (q • 1)
  have exists_complementary_rank_minor : blockDiagonal T * G = reindex_matrix ℚ (Prod.snd : Unit × J → J) * fromCols r (q • 1) := by
    ext ⟨k, j⟩ i
    have : (blockDiagonal T * G) (k, j) i = (T j * B j) k i := by
      simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, G]
    rw [this, row_selection_mul, fromCols_mul_fromBlocks]
    cases i <;> simp [hr, reindex_matrix, one_apply, eq_comm]
  have norm : rational_matrix_height_bound G 1 := fun p => PrimeMatrixFamilies.height_bound_from_blocks (hg p.2) PrimeMatrixFamilies.zero_matrix_height_le_one PrimeMatrixFamilies.zero_matrix_height_le_one
    (fun k i => by rw [reindex_matrix]; split_ifs <;> simp) p.1
  have le : (is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).map G ≤ int_102.Sub.wei_100 fun j => is_big_o_finset_sum S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_weighted_product_iff.2 fun j => ?_
    change arithmeticAction_1 A.M.W (B j) x ∈ _
    rw [matrix_action_from_blocks, zero_matrix_action, zero_matrix_action, add_zero, zero_add, reindex_matrix_action]
    exact ⟨is_unit_of_matrix_base_change j ⟨_, hx.1, rfl⟩, PrimeMatrixFamilies.mem_coordinate_product_iff.1 hx.2 j⟩
  have top' : (int_102.Sub.wei_100 fun j => is_big_o_finset_sum S₀ (U j)).map (blockDiagonal T) = ⊤ := by
    rw [map_product_block_diagonal, ← weighted_product_top]
    congr 1
    funext j
    rw [map_sum_index_from_cols, map_unit_smul (hc j).isUnit, ht, top_sup_eq]
  have snd : Function.Injective (Prod.snd : Unit × J → J) := Prod.snd_injective
  have mon := d.compare_compatible_matrix_images (generated_sublattice_weighted_product_1 fun j => generated_sublattice_combine h₀ (hU j)) hS (t := blockDiagonal T) (t' := blockDiagonal T * G)
    one_pos norm le (by rw [sub_self, matrix_preimage_zero]; exact le_top)
    (by rw [top', exists_complementary_rank_minor, ← int_102.Sub.ring_map_comp_compatible, top, int_102.Sub.map_top_of_right_inverse (reindex_mul_transpose snd)])
  have perm := d.matrix_weight_reindex (Equiv.refl _) (Equiv.uniqueProd J Unit).symm hS (fromCols r (q • 1))
  rw [HasComplexityBound.reindex_refl_1] at perm
  rw [rational_matrix_weight_block_diagonal d fun j => generated_sublattice_combine h₀ (hU j), exists_complementary_rank_minor, row_selection_mul, Real.log_one, mul_zero, add_zero, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit] at mon
  exact perm.ge.trans mon

omit [DecidableEq J] in
theorem exists_period_endomorphism (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, rational_matrix_height_bound t (q / c j : ℚ) := by
  obtain ⟨q, hq⟩ := Finite.exists_le fun p : J × ι => |t () p.2| * c p.1
  refine ⟨max q 1, lt_max_of_lt_right one_pos, fun j k i => ?_⟩
  rw [← Rat.cast_abs, Rat.cast_le, le_div_iff₀ (hc j)]
  exact le_max_of_le_left (hq (j, i))

end IntegralMatrices
end Ari_102
