module

public import P.MemReindexIff_M97536
import P.HasSumLogPrimeMulValuation_M39212

@[expose] public section

open scoped BigOperators ENNReal
noncomputable section
namespace Ari_102
namespace has_hilbert_growth
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  {A : DenseRationalPlaceSystem} {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem local_matrix_error_congr (ℓ : Nat.Primes) {t t' : Matrix κ ι ℤ} (h : S ≤ exi_108 (cast_int_matrix ℚ t - cast_int_matrix ℚ t') ⊥) :
    A.local_matrix_error ℓ t S = A.local_matrix_error ℓ t' S := by
  have h_loc_16210 : A.disjoint_average_norm_dist_bounds ℓ S ≤ exi_108 (t - t') ⊥ := by
    rw [← inf_eq_left.2 h, ← cast_complex_matrix_sub, map_inf_int_matrix_ker]
    exact inf_le_right
  rw [local_matrix_error, local_matrix_error, submodule_map_congr h, submodule_map_congr h_loc_16210]

theorem local_matrix_error_block_bound [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    A.local_matrix_error ℓ t S = A.local_matrix_error ℓ (fromCols t t') (is_big_o_finset_sum S S') +
      A.local_matrix_error ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) := by
  have hle : (A.disjoint_average_norm_dist_bounds ℓ S).map t ⊔ (A.disjoint_average_norm_dist_bounds ℓ S').map t' ≤ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) :=
    sup_le (A.local_subspace_map ℓ t S) ((A.local_subspace_map ℓ t' S').trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone h))
  have h_loc_10773 := comap_block_projection_eq_inf S S' (cast_int_matrix ℚ t) (cast_int_matrix ℚ t')
  rw [inf_eq_left.2 (map_le_iff_le_comap_1.1 h)] at h_loc_10773
  rw [local_matrix_error, local_matrix_error, local_matrix_error, map_inf_int_matrix_ker, A.prime_comparison_eq, comap_block_projection_eq_inf, local_bound_matrix_image, cast_int_matrix_from_cols_1, cast_int_matrix_from_cols_1, cast_int_matrix_zero,
    map_int_cast_one_matrix, h_loc_10773, (A.pl ℓ).T.rel_inf_right, ← RelativeSubmoduleMeasure.rel_map_eq_rel_preimage, map_sum_index_from_cols, map_sum_index_from_cols, sup_eq_left.2 h,
    (A.pl ℓ).T.rel_add le_sup_left hle, RelativeSubmoduleMeasure.rel_sup_left]

theorem local_lift_congr {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.local_matrix_error ℓ t S = A.local_matrix_error ℓ t' S') :
    A.local_component_lifting t S = A.local_component_lifting t' S' := by simp only [local_component_lifting, matrix_weight_eq_to_real, h]

theorem local_lifting_eq_zero_of_errors_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.local_matrix_error ℓ t S = 0) : A.local_component_lifting t S = 0 := by
  simp [local_component_lifting, matrix_weight_eq_to_real, h]

theorem local_lifting_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.local_component_lifting t S = 0 :=
  local_lifting_eq_zero_of_errors_zero fun ℓ => matrix_defect_eq_zero_of_left_inverse ℓ h S

def logSum_1 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem log_sum_add (f g : Nat.Primes → ℝ≥0∞) : logSum_1 (fun ℓ => f ℓ + g ℓ) = logSum_1 f + logSum_1 g := by
  simp only [logSum_1, mul_add, ENNReal.tsum_add]

theorem matrix_measure_eq_log_sum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrix_subspace_measure t S = logSum_1 fun ℓ => A.local_matrix_error ℓ t S := rfl

theorem log_sum_padic_valuations (q : ℤ) : logSum_1 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hsum := has_sum_log_prime_mul_valuation q
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hsum.summable]
  exact tsum_congr fun ℓ => by rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_int_nonneg (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg q

variable (d : SubspaceDegree A)
include d

theorem local_lifting_add (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.local_component_lifting t S + A.local_component_lifting t' S' = (logSum_1 fun ℓ => A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S').toReal := by
  rw [log_sum_add, local_component_eq_to_real (d.summable t S hS), local_component_eq_to_real (d.summable t' S' hS'),
    ← ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), matrix_measure_eq_log_sum, matrix_measure_eq_log_sum]

theorem local_error_add_of_generated {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.GeneratedSublattice X) (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.local_matrix_error ℓ u X = A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S') : A.local_component_lifting u X = A.local_component_lifting t S + A.local_component_lifting t' S' := by
  rw [local_lifting_add d hS hS', local_component_eq_to_real (d.summable u X hX), matrix_measure_eq_log_sum, funext h]

theorem local_lift_scale (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.local_component_lifting (q • t) S = A.local_component_lifting t S + Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)| := by
  rw [local_component_eq_to_real (d.summable _ S hS), local_component_eq_to_real (d.summable t S hS), auxiliary_space_log_estimate hq,
    ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Fin_101.subspace_measure_nonneg_1 _) (log_abs_int_nonneg q))]

theorem local_lifting_mul_nonsingular [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} (ht : prime_degree_bounds_map_cast_int_matrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.local_component_lifting (p * t) S = A.local_component_lifting t S + Real.log |(p.det : ℝ)| := by
  rw [local_component_eq_to_real (d.summable _ S hS), local_component_eq_to_real (d.summable t S hS), matrix_measure_eq_log_sum, funext fun ℓ => local_matrix_error_mul ℓ hp ht,
    log_sum_add, log_sum_padic_valuations, ← matrix_measure_eq_log_sum, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_int_nonneg _)]

theorem local_lifting_mul_add_kernel (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.local_component_lifting (s * t) S + A.local_component_lifting t (local_bound_matrix_image (s * t) S) = A.local_component_lifting s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_component_lifting t S := by
  rw [local_lifting_add d hS (generated_sublattice_map_3 _ hS), local_lifting_add d (generated_sublattice_map_2 _ hS) hS]
  refine congrArg (fun f => (logSum_1 f).toReal) (funext fun ℓ => ?_)
  rw [← auxiliary_space_error_bound, ← local_matrix_image_mul]
  rfl

theorem density_smul (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing S (q • t) = d.compact_chart_density_gluing S t + Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [SubspaceDegree.compact_chart_density_gluing, SubspaceDegree.compact_chart_density_gluing, local_lift_scale d hS hq, binary_monomial_row_succ hq' (cast_int_matrix_zsmul q t), inf_binary_row_kernel hq' (cast_int_matrix_zsmul q t), add_assoc]

theorem matrix_relation_of_equal_tests {t t' : Matrix κ ι ℤ} (h : S ≤ exi_108 (cast_int_matrix ℚ t - cast_int_matrix ℚ t') ⊥) : d.compact_chart_density_gluing S t = d.compact_chart_density_gluing S t' := by
  rw [SubspaceDegree.compact_chart_density_gluing, SubspaceDegree.compact_chart_density_gluing, local_lift_congr fun ℓ => local_matrix_error_congr ℓ h, local_bound_matrix_image, scheme_hom_ker_eq h, prime_degree_bounds_map_cast_int_matrix, submodule_map_congr h]

theorem density_eq_zero_of_image_bot {t : Matrix κ ι ℤ} (h : prime_degree_bounds_map_cast_int_matrix t S = ⊥) : d.compact_chart_density_gluing S t = 0 := by
  have exists_det_difference_representation : local_bound_matrix_image t S = S := inf_eq_left.2 (map_le_iff_le_comap_1.1 h.le)
  have h_loc_6126 : A.local_component_lifting t S = 0 := local_lifting_eq_zero_of_errors_zero fun ℓ => (A.pl ℓ).T.ree_100 (by
    rw [show S.map (cast_int_matrix ℚ t) = ⊥ from h, local_image_bot]
    exact bot_le)
  rw [SubspaceDegree.compact_chart_density_gluing, exists_det_difference_representation, h, h_loc_6126, degree_bound_of_coordinates_mem]
  ring

theorem split_matrix_decomposition [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.compact_chart_density_gluing S t = d.deg S - d.deg (prime_degree_bounds_map_cast_int_matrix t S) := by
  have h' : cast_int_matrix ℚ s * cast_int_matrix ℚ t = 1 := by rw [← rat_cast_matrix_mul, h, map_int_cast_one_matrix]
  rw [SubspaceDegree.compact_chart_density_gluing, local_lifting_eq_zero_of_left_inverse h, local_bound_matrix_image, map_bot_of_left_inverse h', inf_bot_eq, degree_bound_of_coordinates_mem, sub_zero, add_zero]

theorem density_from_blocks (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.compact_chart_density_gluing (is_big_o_finset_sum S S') (fromBlocks t 0 0 t') = d.compact_chart_density_gluing S t + d.compact_chart_density_gluing S' t' := by
  rw [SubspaceDegree.compact_chart_density_gluing, local_error_add_of_generated d (generated_sublattice_combine hS hS') hS hS' fun ℓ => local_matrix_error_block_add ℓ t t' S S', local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix,
    cast_block_diagonal, sum_index_inf_block_kernel, map_sum_index_block_diagonal, d.sum_index_submodule _ _ hS hS', d.sum_index_submodule _ _ (generated_sublattice_map_3 t hS) (generated_sublattice_map_3 t' hS'),
    d.sum_index_submodule _ _ (generated_sublattice_map_2 _ hS) (generated_sublattice_map_2 _ hS'), SubspaceDegree.compact_chart_density_gluing, SubspaceDegree.compact_chart_density_gluing]
  ring

theorem density_reindex (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing (exists_perm_iff_constant_on_classes e S) (t.submatrix f.symm e.symm) = d.compact_chart_density_gluing S t := by
  have cast : cast_int_matrix ℚ (t.submatrix f.symm e.symm) = (cast_int_matrix ℚ t).submatrix f.symm e.symm := rfl
  rw [SubspaceDegree.compact_chart_density_gluing, local_lift_congr fun ℓ => local_matrix_error_reindex ℓ e f t S, local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast, reindex_inf_kernel, map_submatrix_reindex, d.reindex e _ hS,
    d.reindex e _ (generated_sublattice_map_3 t hS), d.reindex f _ (generated_sublattice_map_2 _ hS), SubspaceDegree.compact_chart_density_gluing]

theorem chart_density_gluing_action (g : configuration_permutation_subgroup prime_measure_index) (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing ((A.act.hom g).app ι S) t = d.compact_chart_density_gluing S t := by
  have exists_det_difference_representation : local_bound_matrix_image t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (local_bound_matrix_image t S) := by
    rw [int_102.Hom.app_inf, (A.act.hom g).matrix_identity_2, int_102.Hom.app_bot]
  rw [SubspaceDegree.compact_chart_density_gluing, local_lift_congr fun ℓ => local_matrix_error_invariant ℓ g t S, exists_det_difference_representation, prime_degree_bounds_map_cast_int_matrix, ← (A.act.hom g).map_polynomial_action, d.act g _ hS,
    d.act g _ (generated_sublattice_map_3 t hS), d.act g _ (generated_sublattice_map_2 _ hS), SubspaceDegree.compact_chart_density_gluing]

theorem density_mul [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} (ht : prime_degree_bounds_map_cast_int_matrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.compact_chart_density_gluing S (p * t) = d.compact_chart_density_gluing S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (cast_int_matrix ℚ p).det := by
    rw [cast_int_matrix, ← Int.cast_det]
    exact (Int.cast_ne_zero.2 hp).isUnit
  have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (p * t) S = prime_degree_bounds_map_cast_int_matrix t S := by
    rw [arithmetic_action_mul_image, ht]
    exact int_102.Sub.map_top_of_right_inverse (Matrix.mul_nonsing_inv _ hu)
  have exists_det_difference_representation : local_bound_matrix_image (p * t) S = local_bound_matrix_image t S := by
    rw [local_bound_matrix_image, rat_cast_matrix_mul, ← matrix_pullback_comp, map_bot_of_left_inverse (Matrix.nonsing_inv_mul _ hu)]
  rw [SubspaceDegree.compact_chart_density_gluing, h_loc_2541, exists_det_difference_representation, local_lifting_mul_nonsingular d hS ht hp, SubspaceDegree.compact_chart_density_gluing, add_assoc]

theorem chart_density_change_basis (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing S (s * t) + d.compact_chart_density_gluing (local_bound_matrix_image (s * t) S) t = d.compact_chart_density_gluing S t + d.compact_chart_density_gluing (prime_degree_bounds_map_cast_int_matrix t S) s := by
  have := local_lifting_mul_add_kernel d hS s t
  simp only [SubspaceDegree.compact_chart_density_gluing, matrix_kernel_intersection, local_matrix_image_mul, arithmetic_action_mul_image]
  linarith

theorem density_sub_image [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    d.compact_chart_density_gluing (is_big_o_finset_sum S S') (fromCols t t') = d.compact_chart_density_gluing S t -
      d.compact_chart_density_gluing (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have hX := generated_sublattice_combine hS hS'
  have h_loc_6126 := local_error_add_of_generated d hS hX (generated_sublattice_map_3 _ hX) fun ℓ => local_matrix_error_block_bound ℓ h
  have h_loc_2541 : prime_degree_bounds_map_cast_int_matrix (fromCols t t') (is_big_o_finset_sum S S') = prime_degree_bounds_map_cast_int_matrix t S := by
    rw [prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_from_cols_1, map_sum_index_from_cols, sup_eq_left.2 h]
  have h_loc_10773 : prime_degree_bounds_map_cast_int_matrix (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) = S' := by
    rw [prime_degree_bounds_map_cast_int_matrix, local_bound_matrix_image, cast_int_matrix_from_cols_1, cast_int_matrix_from_cols_1, cast_int_matrix_zero, map_int_cast_one_matrix, comap_block_projection_eq_inf]
    exact inf_eq_left.2 (map_le_iff_le_comap_1.1 h)
  have exists_det_difference_representation : local_bound_matrix_image (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) =
      is_big_o_finset_sum (local_bound_matrix_image t S) ⊥ := by
    rw [local_bound_matrix_image, local_bound_matrix_image, cast_int_matrix_from_cols_1, cast_int_matrix_from_cols_1, cast_int_matrix_zero, map_int_cast_one_matrix, sum_index_inf_block_kernels]
  simp only [SubspaceDegree.compact_chart_density_gluing, h_loc_2541, h_loc_10773, exists_det_difference_representation]
  rw [d.sum_index_submodule _ _ hS hS', d.sum_index_submodule _ _ (generated_sublattice_map_3 t hS) generated_sublattice_bot_1, degree_bound_of_coordinates_mem]
  linarith

end has_hilbert_growth
end Ari_102
