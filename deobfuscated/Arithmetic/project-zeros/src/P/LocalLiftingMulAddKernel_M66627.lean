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
  have e := A.map_inf_int_matrix_ker ℓ (t - t') S
  rw [show local_bound_matrix_image (t - t') S = S from inf_eq_left.2 (by rwa [cast_complex_matrix_sub])] at e
  simp only [DenseRationalPlaceSystem.local_matrix_error]
  rw [submodule_map_congr h, submodule_map_congr (inf_eq_left.1 e.symm)]

private theorem auxiliary_space_from_cols_left {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    prime_degree_bounds_map_cast_int_matrix (fromCols t t') (is_big_o_finset_sum S S') = prime_degree_bounds_map_cast_int_matrix t S := by
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_from_cols_1, int_102.Sub.map_sum_index_from_cols]
  exact sup_eq_left.2 h

private theorem matrix_image_from_cols_right [DecidableEq ι'] {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ} (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    prime_degree_bounds_map_cast_int_matrix (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) = S' := by
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, DenseRationalPlaceSystem.local_bound_matrix_image, cast_int_matrix_from_cols_1, cast_int_matrix_zero, map_int_cast_one_matrix, comap_block_projection_eq_inf]
  exact inf_eq_left.2 (int_102.Sub.map_le_iff_le_comap_1.1 h)

theorem local_matrix_error_block_bound [DecidableEq ι'] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    A.local_matrix_error ℓ t S = A.local_matrix_error ℓ (fromCols t t') (is_big_o_finset_sum S S') +
      A.local_matrix_error ℓ (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) := by
  simp only [DenseRationalPlaceSystem.local_matrix_error, auxiliary_space_from_cols_left h, matrix_image_from_cols_right h]
  rw [A.map_inf_int_matrix_ker, A.prime_comparison_eq, comap_block_projection_eq_inf, int_102.Sub.map_sum_index_from_cols, (A.pl ℓ).T.rel_inf_right]
  have hle : int_102.Sub.map t (A.disjoint_average_norm_dist_bounds ℓ S) ⊔ int_102.Sub.map t' (A.disjoint_average_norm_dist_bounds ℓ S') ≤ A.disjoint_average_norm_dist_bounds ℓ (prime_degree_bounds_map_cast_int_matrix t S) :=
    sup_le (A.local_subspace_map ℓ t S) ((A.local_subspace_map ℓ t' S').trans ((A.disjoint_average_norm_dist_bounds ℓ).monotone h))
  rw [(A.pl ℓ).T.rel_add le_sup_left hle, sup_comm, (A.pl ℓ).T.rel_map]

theorem local_lift_congr {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ} (h : ∀ ℓ, A.local_matrix_error ℓ t S = A.local_matrix_error ℓ t' S') :
    A.local_component_lifting t S = A.local_component_lifting t' S' := by simp only [DenseRationalPlaceSystem.local_component_lifting, matrix_weight_eq_to_real, h]

theorem local_lifting_eq_zero_of_errors_zero {t : Matrix κ ι ℤ} (h : ∀ ℓ, A.local_matrix_error ℓ t S = 0) : A.local_component_lifting t S = 0 := by
  simp [DenseRationalPlaceSystem.local_component_lifting, matrix_weight_eq_to_real, h]

theorem local_lifting_eq_zero_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) : A.local_component_lifting t S = 0 :=
  local_lifting_eq_zero_of_errors_zero fun ℓ => matrix_defect_eq_zero_of_left_inverse ℓ h S

def logSum_1 (f : Nat.Primes → ℝ≥0∞) : ℝ≥0∞ := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ

theorem log_sum_add (f g : Nat.Primes → ℝ≥0∞) : logSum_1 (fun ℓ => f ℓ + g ℓ) = logSum_1 f + logSum_1 g := by
  simp only [logSum_1, mul_add, ENNReal.tsum_add]

theorem matrix_measure_eq_log_sum (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.matrix_subspace_measure t S = logSum_1 fun ℓ => A.local_matrix_error ℓ t S := rfl

theorem log_sum_padic_valuations (q : ℤ) : logSum_1 (fun ℓ => (padicValInt ℓ q : ℕ)) = ENNReal.ofReal (Real.log |(q : ℝ)|) := by
  have hs := has_sum_log_prime_mul_valuation q
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    hs.summable]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ENNReal.ofReal_natCast]

theorem log_abs_int_nonneg (q : ℤ) : 0 ≤ Real.log |(q : ℝ)| :=
  Real.log_abs (q : ℝ) ▸ Real.log_intCast_nonneg q

variable (d : SubspaceDegree A)
include d

theorem local_lifting_add (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    A.local_component_lifting t S + A.local_component_lifting t' S' = (logSum_1 fun ℓ => A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S').toReal := by
  have e : (logSum_1 fun ℓ => A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S') = A.matrix_subspace_measure t S + A.matrix_subspace_measure t' S' :=
    log_sum_add _ _
  rw [e, ENNReal.toReal_add (d.summable t S hS) (d.summable t' S' hS'), local_component_eq_to_real (d.summable t S hS),
    local_component_eq_to_real (d.summable t' S' hS')]

theorem local_error_add_of_generated {μ' : Type} [Fintype μ'] {X : A.M.Sub μ} (hX : A.GeneratedSublattice X) (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S')
    {u : Matrix μ' μ ℤ} {t : Matrix κ ι ℤ} {t' : Matrix κ' ι' ℤ}
    (h : ∀ ℓ, A.local_matrix_error ℓ u X = A.local_matrix_error ℓ t S + A.local_matrix_error ℓ t' S') : A.local_component_lifting u X = A.local_component_lifting t S + A.local_component_lifting t' S' := by
  rw [local_lifting_add d hS hS', local_component_eq_to_real (d.summable u X hX), matrix_measure_eq_log_sum]
  simp only [h]

theorem local_lift_scale (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    A.local_component_lifting (q • t) S = A.local_component_lifting t S + Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)| := by
  have hlg : 0 ≤ Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)| := mul_nonneg ENNReal.toReal_nonneg (log_abs_int_nonneg q)
  rw [local_component_eq_to_real (d.summable (q • t) S hS), auxiliary_space_log_estimate hq, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hlg, local_component_eq_to_real (d.summable t S hS)]

theorem local_lifting_mul_nonsingular [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} (ht : prime_degree_bounds_map_cast_int_matrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : A.local_component_lifting (p * t) S = A.local_component_lifting t S + Real.log |(p.det : ℝ)| := by
  have e : (logSum_1 fun ℓ => A.local_matrix_error ℓ (p * t) S) = A.matrix_subspace_measure t S + ENNReal.ofReal (Real.log |(p.det : ℝ)|) := by
    rw [matrix_measure_eq_log_sum, ← log_sum_padic_valuations, ← log_sum_add]
    exact congrArg logSum_1 (funext fun ℓ => local_matrix_error_mul ℓ hp ht)
  rw [local_component_eq_to_real (d.summable (p * t) S hS), matrix_measure_eq_log_sum, e, ENNReal.toReal_add (d.summable t S hS) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (log_abs_int_nonneg _), local_component_eq_to_real (d.summable t S hS)]

theorem local_lifting_mul_add_kernel (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    A.local_component_lifting (s * t) S + A.local_component_lifting t (local_bound_matrix_image (s * t) S) = A.local_component_lifting s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_component_lifting t S := by
  have loc : ∀ ℓ, A.local_matrix_error ℓ (s * t) S + A.local_matrix_error ℓ t (local_bound_matrix_image (s * t) S) =
      A.local_matrix_error ℓ s (prime_degree_bounds_map_cast_int_matrix t S) + A.local_matrix_error ℓ t S := fun ℓ => by
    rw [← auxiliary_space_error_bound ℓ s t S, ← local_matrix_image_mul]
    rfl
  rw [local_lifting_add d hS (generated_sublattice_map_3 _ hS), local_lifting_add d (generated_sublattice_map_2 _ hS) hS]
  simp only [loc]

theorem density_smul (hS : A.GeneratedSublattice S) {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing S (q • t) = d.compact_chart_density_gluing S t + Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix t S) * Real.log |(q : ℝ)| := by
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [binary_monomial_row_succ hq' (cast_int_matrix_zsmul q t) S, inf_binary_row_kernel hq' (cast_int_matrix_zsmul q t) S, local_lift_scale d hS hq t]
  ring

theorem matrix_relation_of_equal_tests {t t' : Matrix κ ι ℤ} (h : S ≤ exi_108 (cast_int_matrix ℚ t - cast_int_matrix ℚ t') ⊥) : d.compact_chart_density_gluing S t = d.compact_chart_density_gluing S t' := by
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [show local_bound_matrix_image t S = local_bound_matrix_image t' S from scheme_hom_ker_eq h, show prime_degree_bounds_map_cast_int_matrix t S = prime_degree_bounds_map_cast_int_matrix t' S from submodule_map_congr h,
    local_lift_congr fun ℓ => local_matrix_error_congr ℓ h]

theorem density_eq_zero_of_image_bot {t : Matrix κ ι ℤ} (h : prime_degree_bounds_map_cast_int_matrix t S = ⊥) : d.compact_chart_density_gluing S t = 0 := by
  have hk : local_bound_matrix_image t S = S := inf_eq_left.2 (int_102.Sub.map_le_iff_le_comap_1.1 h.le)
  have ht : A.local_component_lifting t S = 0 := local_lifting_eq_zero_of_errors_zero fun ℓ =>
    (A.pl ℓ).T.ree_100 (((congrArg (A.disjoint_average_norm_dist_bounds ℓ) h).trans (local_image_bot ℓ)).le.trans bot_le)
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [hk, h, ht, degree_bound_of_coordinates_mem d]
  ring

theorem split_matrix_decomposition [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) :
    d.compact_chart_density_gluing S t = d.deg S - d.deg (prime_degree_bounds_map_cast_int_matrix t S) := by
  have hk : local_bound_matrix_image t S = ⊥ := by
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, int_102.Sub.map_bot_of_left_inverse (s := cast_int_matrix ℚ s) (by rw [← rat_cast_matrix_mul, h, map_int_cast_one_matrix]), inf_bot_eq]
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [hk, degree_bound_of_coordinates_mem d, local_lifting_eq_zero_of_left_inverse h]
  ring

theorem density_from_blocks (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ) :
    d.compact_chart_density_gluing (is_big_o_finset_sum S S') (fromBlocks t 0 0 t') = d.compact_chart_density_gluing S t + d.compact_chart_density_gluing S' t' := by
  unfold SubspaceDegree.compact_chart_density_gluing
  simp only [DenseRationalPlaceSystem.local_bound_matrix_image, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, cast_block_diagonal, sum_index_inf_block_kernel, int_102.Sub.map_sum_index_block_diagonal]
  rw [d.sum_index_submodule _ _ hS hS', d.sum_index_submodule _ _ (generated_sublattice_map_3 _ hS) (generated_sublattice_map_3 _ hS'),
    d.sum_index_submodule _ _ (generated_sublattice_map_2 _ hS) (generated_sublattice_map_2 _ hS'),
    local_error_add_of_generated d (generated_sublattice_combine hS hS') hS hS' fun ℓ => local_matrix_error_block_add ℓ t t' S S']
  ring

theorem density_reindex (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing (exists_perm_iff_constant_on_classes e S) (t.submatrix f.symm e.symm) = d.compact_chart_density_gluing S t := by
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [show local_bound_matrix_image (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = exists_perm_iff_constant_on_classes e (local_bound_matrix_image t S) from reindex_inf_kernel e f (cast_int_matrix ℚ t) S,
    show prime_degree_bounds_map_cast_int_matrix (t.submatrix f.symm e.symm) (exists_perm_iff_constant_on_classes e S) = exists_perm_iff_constant_on_classes f (prime_degree_bounds_map_cast_int_matrix t S) from map_submatrix_reindex e f (cast_int_matrix ℚ t) S,
    d.reindex e S hS, d.reindex e _ (generated_sublattice_map_3 t hS), d.reindex f _ (generated_sublattice_map_2 _ hS),
    local_lift_congr fun ℓ => local_matrix_error_reindex ℓ e f t S]

theorem chart_density_gluing_action (g : configuration_permutation_subgroup prime_measure_index) (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing ((A.act.hom g).app ι S) t = d.compact_chart_density_gluing S t := by
  have hk : local_bound_matrix_image t ((A.act.hom g).app ι S) = (A.act.hom g).app ι (local_bound_matrix_image t S) := by
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, int_102.Hom.app_inf, int_102.Hom.matrix_identity_2, int_102.Hom.app_bot]
  have hi : prime_degree_bounds_map_cast_int_matrix t ((A.act.hom g).app ι S) = (A.act.hom g).app κ (prime_degree_bounds_map_cast_int_matrix t S) :=
    ((A.act.hom g).map_polynomial_action _ S).symm
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [hk, hi, d.act g S hS, d.act g _ (generated_sublattice_map_3 t hS), d.act g _ (generated_sublattice_map_2 _ hS),
    local_lift_congr fun ℓ => local_matrix_error_invariant ℓ g t S]

theorem density_mul [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℤ} (ht : prime_degree_bounds_map_cast_int_matrix t S = ⊤) {p : Matrix κ κ ℤ}
    (hp : p.det ≠ 0) : d.compact_chart_density_gluing S (p * t) = d.compact_chart_density_gluing S t + Real.log |(p.det : ℝ)| := by
  have hu : IsUnit (cast_int_matrix ℚ p).det := by
    rw [show (cast_int_matrix ℚ p).det = (p.det : ℚ) from ((Int.castRingHom ℚ).map_det p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hk : local_bound_matrix_image (p * t) S = local_bound_matrix_image t S := by
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, rat_cast_matrix_mul, ← int_102.Sub.matrix_pullback_comp, int_102.Sub.map_bot_of_left_inverse (Matrix.nonsing_inv_mul _ hu)]
  have hi : prime_degree_bounds_map_cast_int_matrix (p * t) S = prime_degree_bounds_map_cast_int_matrix t S := by
    rw [arithmetic_action_mul_image, ht]
    exact int_102.Sub.map_top_of_right_inverse (Matrix.mul_nonsing_inv _ hu)
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [hk, hi, local_lifting_mul_nonsingular d hS ht hp]
  ring

theorem chart_density_change_basis (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    d.compact_chart_density_gluing S (s * t) + d.compact_chart_density_gluing (local_bound_matrix_image (s * t) S) t = d.compact_chart_density_gluing S t + d.compact_chart_density_gluing (prime_degree_bounds_map_cast_int_matrix t S) s := by
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [matrix_kernel_intersection, local_matrix_image_mul, arithmetic_action_mul_image]
  linarith [local_lifting_mul_add_kernel d hS s t]

theorem density_sub_image [DecidableEq ι'] (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') {t : Matrix κ ι ℤ} {t' : Matrix κ ι' ℤ}
    (h : prime_degree_bounds_map_cast_int_matrix t' S' ≤ prime_degree_bounds_map_cast_int_matrix t S) :
    d.compact_chart_density_gluing (is_big_o_finset_sum S S') (fromCols t t') = d.compact_chart_density_gluing S t -
      d.compact_chart_density_gluing (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) (fromCols (0 : Matrix ι' ι ℤ) (1 : Matrix ι' ι' ℤ)) := by
  have h_le_515 : local_bound_matrix_image (fromCols (0 : Matrix ι' ι ℤ) 1) (local_bound_matrix_image (fromCols t t') (is_big_o_finset_sum S S')) = is_big_o_finset_sum (local_bound_matrix_image t S) ⊥ := by
    simp only [DenseRationalPlaceSystem.local_bound_matrix_image, cast_int_matrix_from_cols_1, cast_int_matrix_zero, map_int_cast_one_matrix, sum_index_inf_block_kernels]
  have e := local_error_add_of_generated d hS (generated_sublattice_combine hS hS') (generated_sublattice_map_3 _ (generated_sublattice_combine hS hS')) fun ℓ => local_matrix_error_block_bound ℓ h
  unfold SubspaceDegree.compact_chart_density_gluing
  rw [h_le_515, auxiliary_space_from_cols_left h, matrix_image_from_cols_right h, d.sum_index_submodule _ _ hS hS', d.sum_index_submodule _ _ (generated_sublattice_map_3 t hS) (generated_sublattice_bot_1), degree_bound_of_coordinates_mem d]
  linarith

end has_hilbert_growth
end Ari_102
