module

public import P.TendstoSingleDepthWeight_M75561
import P.FiberConstantEqSqrt_M11857
import P.DepthWeightLePairing_M47583
import P.PairingBoundOfFiltrationLevel_M74142

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

section PolynomialMatrixMethods
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) (c c' : FixedPairDecomposition M)
include hg
variable [Infinite K]
omit hg in
theorem FixedPairDecomposition.tendsto_bilinear_form_cofinite :
    Tendsto (fun s : OnePoint K => matrix_family_bilinear_form (c.exi_113 (field_range_le_of_ratios_generate s)) (c'.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (c.polynomial_measure_constant c')) :=
  c.measure_constant_eq_integral_constant c' ▸ c.tendsto_pairing_cofinite c'
omit hg in
theorem FixedPairDecomposition.pair_measure_comparison {p : K × K} (hp : p ≠ 0) : c.polynomial_measure_constant c' ≤ matrix_family_bilinear_form (c.exi_113 p) (c'.exi_113 p) := by
  rw [c.measure_constant_eq_integral_constant, ← one_mul (c.integral_constant_2 c')]
  exact (fiber_model_monotone hp).scaled_pairing_le_bilinear_form (fun _ => rfl) fun _ => rfl
omit hg in
theorem FixedPairDecomposition.invariant_eq_square {p : K × K} (hp : p ≠ 0) : c.polynomial_measure_constant c = isi_100 (c.exi_113 p) ^ 2 := by
  rw [c.measure_constant_eq_integral_constant, ← one_mul (c.integral_constant_2 c)]
  exact (fiber_model_monotone hp).scaled_self_pairing_eq_norm_sq fun _ => rfl
theorem FixedPairDecomposition.glued_residue_pairing_eq (q : ℕ) : q * c.polynomial_measure_constant c' ≤ matrix_family_bilinear_form (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q) :=
  c.measure_constant_eq_integral_constant c' ▸ (glued_model_monotone hg q).scaled_pairing_le_bilinear_form (fun _ => rfl) fun _ => rfl
theorem FixedPairDecomposition.lifted_square_eq_level_mul (q : ℕ) : isi_100 (c.exists_glued_residue_data g hg q) ^ 2 = q * c.polynomial_measure_constant c :=
  c.measure_constant_eq_integral_constant c ▸ ((glued_model_monotone hg q).scaled_self_pairing_eq_norm_sq fun _ => rfl).symm
private theorem FixedPairDecomposition.glued_residue_norm_eq_sqrt_mul (q : ℕ) : isi_100 (c.exists_glued_residue_data g hg q) = √q * √(c.polynomial_measure_constant c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.lifted_square_eq_level_mul hg, Real.sqrt_sq (matrix_norm_nonneg _)]
private theorem FixedPairDecomposition.dist_glued_le (q : ℕ) : dist (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q) ≤ √q * c.polynomial_measure_constant_1 c' := by
  rw [FixedPairDecomposition.polynomial_measure_constant_1, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_symm_integral, c.lifted_square_eq_level_mul hg, c'.lifted_square_eq_level_mul hg]
  linarith [FixedPairDecomposition.glued_residue_pairing_eq hg c c' q]
omit hg in
theorem FixedPairDecomposition.exists_cofinite_pairing_limit (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r) := c.fiber_pairing_bound z
theorem FixedPairDecomposition.estimate_add_limit_le_translate (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z' (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r)) :
    c.estimate_of_single_depth_weight g z + r ≤ c.estimate_of_single_depth_weight g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (h_arg_9408.le_of_normalized_limits (h_arg_9408.tendsto_neg_slope r) (c.tendsto_filtration_difference_quotient hg z _) fun q => ?_)
  have := pairing_box_add_of_opposite (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration z q) (coordinate_filtration fun _ => z')
  rw [FixedPairDecomposition.pairing_bound_of_filtration_level, filtration_add_const, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration z q)]
  linarith [c.mul_le_residue_pairing hg hr q]
set_option linter.unusedSectionVars false in
theorem FixedPairDecomposition.depth_weight_le_pairing (z : M.F) : c.estimate_of_single_depth_weight g z ≤ matrix_family_bilinear_form z (c.exi_113 (matrix_coordinate_pair g)) := by
  have hp : matrix_coordinate_pair g ≠ 0 := fun h => hg (by
    rw [matrix_coordinate_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (SaturatedSiegelFamilyData.const S).estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((SaturatedSiegelFamilyData.const S).exi_113 (matrix_coordinate_pair g))) z := fun S => by
    rw [SaturatedSiegelFamilyData.residual_bilinear_identity hg, SaturatedSiegelFamilyData.const_fiber]
  have bot : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((SaturatedSiegelFamilyData.const ⊥).exi_113 (matrix_coordinate_pair g))) z = 0 := by rw [SaturatedSiegelFamilyData.const_fiber, Mri_100.residual_bot, bilinear_form_zero_left]
  rw [c.estimate_eq_of_top (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity hg, Mri_100.pairing_top_eq]), matrix_family_pairing_comm,
    (fiber_model_monotone hp).bilinear_form_of_steps (c := c) (fun _ => rfl)]
  exact c.step_functional_mono ((const _).trans bot) bot (const _) fun a => (c.step a).depth_weight_le_pairing hg z
theorem FixedPairDecomposition.single_depth_weight_lipschitz (z z' : M.F) :
    (c.estimate_of_single_depth_weight g z - c.estimate_of_single_depth_weight g z') - (c'.estimate_of_single_depth_weight g z - c'.estimate_of_single_depth_weight g z') ≤ dist z z' * c.polynomial_measure_constant_1 c' := by
  refine h_arg_9408.le_of_normalized_limits (u := fun q => c.pairing_bound_of_filtration_level hg z' z q - c'.pairing_bound_of_filtration_level hg z' z q) ?_ (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_filtration_difference_quotient hg z' z).sub (c'.tendsto_filtration_difference_quotient hg z' z)
  have := (pairing_mixed_sub_le (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (FixedPairDecomposition.dist_glued_le hg c c' q) dist_nonneg)
  rw [dist_filtration_eq_sqrt_mul_1, h_arg_9408.sqrt_mul_pair_eq_cast_mul] at this
  rw [FixedPairDecomposition.pairing_bound_of_filtration_level, FixedPairDecomposition.pairing_bound_of_filtration_level]
  linarith
theorem FixedPairDecomposition.weight_sub_le_dist_mul_sqrt (z z' : M.F) : c.estimate_of_single_depth_weight g z - c.estimate_of_single_depth_weight g z' ≤ dist z z' * √(c.polynomial_measure_constant c) := by
  refine h_arg_9408.le_of_normalized_limits (c.tendsto_filtration_difference_quotient hg z' z) (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  rw [FixedPairDecomposition.pairing_bound_of_filtration_level, matrix_family_pairing_comm, matrix_family_pairing_comm (subspace_complexity_filtration z' q), ← h_arg_9408.sqrt_mul_pair_eq_cast_mul, ← dist_filtration_eq_sqrt_mul_1, ← c.glued_residue_norm_eq_sqrt_mul hg, mul_comm]
  exact pairing_sub_le_dist_mul_norm _ _ _
set_option linter.unusedSectionVars false in
theorem FixedPairDecomposition.depth_weight_measure_condition : real_function_measure_condition (c.estimate_of_single_depth_weight g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_single_depth_weight hg z).const_mul _).add ((c.tendsto_single_depth_weight hg z').const_mul _))
    (c.tendsto_single_depth_weight hg _) fun q => ?_
  have := pairing_measure_condition (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) t ht
  simp only [← mul_div_assoc, ← add_div, filtration_geodesic z z' q ht, matrix_family_pairing_comm _ (c.exists_glued_residue_data g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem FixedPairDecomposition.recursive_weight_estimate (z z' : M.F) :
    c.polynomial_measure_constant c' - √(dist z z' ^ 2 + c.polynomial_measure_constant c - 2 * (c.estimate_of_single_depth_weight g z' - c.estimate_of_single_depth_weight g z)) * √(c'.polynomial_measure_constant c') ≤
      c'.estimate_of_single_depth_weight g z' - c'.estimate_of_single_depth_weight g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_filtration_difference_quotient hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_filtration_difference_quotient hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have difference_eq_sum_self_pairings := h_arg_9408.local_test_le_bilinear_form_sub (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q)
  have root : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) ^ 2 + isi_100 (c.exists_glued_residue_data g hg q) ^ 2 - 2 * c.pairing_bound_of_filtration_level hg z z' q =
      q * (dist z z' ^ 2 + c.polynomial_measure_constant c - 2 * (c.pairing_bound_of_filtration_level hg z z' q / q)) := by
    rw [dist_subspace_filtration_sq, c.lifted_square_eq_level_mul hg]
    field_simp
  rw [← FixedPairDecomposition.pairing_bound_of_filtration_level, ← FixedPairDecomposition.pairing_bound_of_filtration_level, root, Real.sqrt_mul pos.le, c'.glued_residue_norm_eq_sqrt_mul hg, h_arg_9408.sqrt_mul_pair_eq_cast_mul] at difference_eq_sum_self_pairings
  rw [le_div_iff₀' pos]
  linarith [FixedPairDecomposition.glued_residue_pairing_eq hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedSiegelFamilyData.weight_sub_le_bilinear (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) (z : M.F) :
    𝔟.estimate_of_single_depth_weight g z - h_loc_9128.estimate_of_single_depth_weight g z ≤ isi_100 z * √(𝔟.exi_111 + h_loc_9128.exi_111 - 2 * (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
  refine h_arg_9408.le_of_normalized_limits (u := fun q => 𝔟.matrix_weight g z q - h_loc_9128.matrix_weight g z q) ?_ (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_normalized_depth_weight hg z).sub (h_loc_9128.tendsto_normalized_depth_weight hg z)
  have mab_100 : dist (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) (Mri_100.algebraic_independent_of_adjoin_eq_top (h_loc_9128.exists_glued_residue_data g q)) ≤ √q * √(𝔟.exi_111 + h_loc_9128.exi_111 - 2 * (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_symm_integral, Mri_100.sq_eq_val, Mri_100.sq_eq_val, Mri_100.bilinear_residual_eq_val_inf, (glued_model_monotone hg q).val_eq,
      (glued_model_monotone hg q).val_eq]
    linarith [(glued_model_monotone hg q).paired_model_measure_bound 𝔟 h_loc_9128]
  have := (pairing_mixed_sub_le (subspace_complexity_filtration z q) (subspace_complexity_filtration 0 q) _ _).trans (mul_le_mul_of_nonneg_left mab_100 dist_nonneg)
  rw [dist_filtration_eq_sqrt_mul_1, h_arg_9408.sqrt_mul_pair_eq_cast_mul] at this
  rw [SaturatedSiegelFamilyData.matrix_weight, SaturatedSiegelFamilyData.matrix_weight, isi_100]
  linarith
theorem matrix_action_weight_le (c : FixedPairDecomposition M) (z : M.F) (R : ℕ) (hz : is_bounded_integral_filtration z R) :
    limUnder cofinite (fun s : K => matrix_family_bilinear_form z (c.exi_113 (s, 1))) ≤ c.matrix_action_weight g z R ∧
      c.matrix_action_weight g z R ≤ matrix_family_bilinear_form z (c.exi_113 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.exists_cofinite_pairing_limit z
  have zero : c.estimate_of_single_depth_weight g 0 = 0 := by simp [FixedPairDecomposition.estimate_of_single_depth_weight, SaturatedSiegelFamilyData.scaled_depth_weight_lower_bound hg, Mri_100.projection_eq_zero_of_galois]
  rw [← c.estimate_eq_of_bounded_filtration hg hz, (tendsto_affine_chart_cofinite (F := fun p => matrix_family_bilinear_form z (c.exi_113 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, zero_box_add_1] using c.estimate_add_limit_le_translate hg 0 z hr, c.depth_weight_le_pairing hg z⟩
end PolynomialMatrixMethods
end weighted_atlas_transform
end Ari_102
