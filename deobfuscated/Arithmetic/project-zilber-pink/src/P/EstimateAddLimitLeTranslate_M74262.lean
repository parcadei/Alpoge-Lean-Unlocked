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
private theorem step_fiber_comm (p : K × K) (a : ℝ) : (c.exi_113 p).step a = (c.step a).exi_113 p := IsCompleteFiltration.step_eq_1 _ a
private theorem glued_data_step (q : ℕ) (a : ℝ) : (c.exists_glued_residue_data g hg q).step a = (c.step a).exists_glued_residue_data g q := IsCompleteFiltration.step_eq_1 _ a
private theorem dist_filtration_eq_sqrt_mul (z z' : M.F) (q : ℕ) : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, dist_subspace_filtration_sq, Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]
variable [Infinite K]
theorem FixedPairDecomposition.tendsto_bilinear_form_cofinite :
    Tendsto (fun s : OnePoint K => matrix_family_bilinear_form (c.exi_113 (field_range_le_of_ratios_generate s)) (c'.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 (c.polynomial_measure_constant c')) :=
  c.measure_constant_eq_integral_constant c' ▸ c.tendsto_pairing_cofinite c'
theorem FixedPairDecomposition.pair_measure_comparison {p : K × K} (hp : p ≠ 0) : c.polynomial_measure_constant c' ≤ matrix_family_bilinear_form (c.exi_113 p) (c'.exi_113 p) := by
  simpa [← c.measure_constant_eq_integral_constant] using (fiber_model_monotone (M := M) hp).scaled_pairing_le_bilinear_form (step_fiber_comm c p) (step_fiber_comm c' p)
theorem FixedPairDecomposition.invariant_eq_square {p : K × K} (hp : p ≠ 0) : c.polynomial_measure_constant c = isi_100 (c.exi_113 p) ^ 2 := by
  simpa [← c.measure_constant_eq_integral_constant] using (fiber_model_monotone (M := M) hp).scaled_self_pairing_eq_norm_sq (step_fiber_comm c p)
theorem FixedPairDecomposition.exists_cofinite_pairing_limit (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r) := c.fiber_pairing_bound z
include hg
theorem FixedPairDecomposition.glued_residue_pairing_eq (q : ℕ) : q * c.polynomial_measure_constant c' ≤ matrix_family_bilinear_form (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q) :=
  c.measure_constant_eq_integral_constant c' ▸ (glued_model_monotone hg q).scaled_pairing_le_bilinear_form (glued_data_step hg c q) (glued_data_step hg c' q)
theorem FixedPairDecomposition.lifted_square_eq_level_mul (q : ℕ) : isi_100 (c.exists_glued_residue_data g hg q) ^ 2 = q * c.polynomial_measure_constant c :=
  c.measure_constant_eq_integral_constant c ▸ ((glued_model_monotone hg q).scaled_self_pairing_eq_norm_sq (glued_data_step hg c q)).symm
private theorem FixedPairDecomposition.glued_residue_norm_eq_sqrt_mul (q : ℕ) : isi_100 (c.exists_glued_residue_data g hg q) = √q * √(c.polynomial_measure_constant c) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg q), ← c.lifted_square_eq_level_mul hg q, Real.sqrt_sq (matrix_norm_nonneg _)]
private theorem FixedPairDecomposition.dist_glued_le (q : ℕ) : dist (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q) ≤ √q * c.polynomial_measure_constant_1 c' := by
  rw [FixedPairDecomposition.polynomial_measure_constant_1, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_symm_integral, c.lifted_square_eq_level_mul hg, c'.lifted_square_eq_level_mul hg]
  nlinarith [c.glued_residue_pairing_eq hg c' q]
theorem FixedPairDecomposition.estimate_add_limit_le_translate (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => matrix_family_bilinear_form z' (c.exi_113 (field_range_le_of_ratios_generate s))) cofinite (𝓝 r)) :
    c.estimate_of_single_depth_weight g z + r ≤ c.estimate_of_single_depth_weight g (z ⊞₂ z') := by
  refine h_arg_9408.le_of_normalized_limits (((c.tendsto_single_depth_weight hg z).add (h_arg_9408.tendsto_neg_slope r)).congr
    fun q => (add_div _ _ _).symm) (c.tendsto_single_depth_weight hg (z ⊞₂ z')) fun q => ?_
  simp only [filtration_add_const, matrix_family_pairing_comm _ (c.exists_glued_residue_data g hg q)]
  linarith [c.mul_le_residue_pairing hg hr q, pairing_box_add_of_opposite (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration z q) (coordinate_filtration fun _ => z')]
set_option linter.unusedSectionVars false in
theorem FixedPairDecomposition.depth_weight_le_pairing (z : M.F) : c.estimate_of_single_depth_weight g z ≤ matrix_family_bilinear_form z (c.exi_113 (matrix_coordinate_pair g)) := by
  have R := fiber_model_monotone (M := M) (p := matrix_coordinate_pair g) fun h => hg <| by
    simp_all [matrix_coordinate_pair, Prod.ext_iff, Matrix.det_fin_two]
  rw [c.estimate_eq_of_top (z := z) (by rw [SaturatedSiegelFamilyData.residual_bilinear_identity hg, Mri_100.pairing_top_eq]), matrix_family_pairing_comm, R.bilinear_form_of_steps (step_fiber_comm c _)]
  refine c.step_functional_mono ?_ ?_ ?_ fun a => SaturatedSiegelFamilyData.depth_weight_le_pairing _ hg z <;>
    simp [SaturatedSiegelFamilyData.residual_bilinear_identity hg, Mri_100.residual_bot, matrix_family_bilinear_form, isi_100, dist_comm,
      R.box_parametrization_bot, R.top]
theorem FixedPairDecomposition.single_depth_weight_lipschitz (z z' : M.F) :
    (c.estimate_of_single_depth_weight g z - c.estimate_of_single_depth_weight g z') - (c'.estimate_of_single_depth_weight g z - c'.estimate_of_single_depth_weight g z') ≤ dist z z' * c.polynomial_measure_constant_1 c' := by
  refine h_arg_9408.le_of_normalized_limits (((c.tendsto_filtration_difference_quotient hg z' z).sub (c'.tendsto_filtration_difference_quotient hg z' z)).congr
    fun q => (sub_div _ _ _).symm) (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  have hq := pairing_mixed_sub_le (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q)
  rw [dist_filtration_eq_sqrt_mul] at hq
  have := mul_le_mul_of_nonneg_left (c.dist_glued_le hg c' q) (by positivity : 0 ≤ √q * dist z z')
  simp only [FixedPairDecomposition.pairing_bound_of_filtration_level]
  linarith [h_arg_9408.sqrt_mul_pair_eq_cast_mul q (dist z z') (c.polynomial_measure_constant_1 c')]
theorem FixedPairDecomposition.weight_sub_le_dist_mul_sqrt (z z' : M.F) : c.estimate_of_single_depth_weight g z - c.estimate_of_single_depth_weight g z' ≤ dist z z' * √(c.polynomial_measure_constant c) := by
  refine h_arg_9408.le_of_normalized_limits (c.tendsto_filtration_difference_quotient hg z' z) (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  have h := pairing_sub_le_dist_mul_norm (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q)
  rw [c.glued_residue_norm_eq_sqrt_mul hg, dist_filtration_eq_sqrt_mul] at h
  simp only [FixedPairDecomposition.pairing_bound_of_filtration_level, matrix_family_pairing_comm _ (c.exists_glued_residue_data g hg q)]
  linarith [h_arg_9408.sqrt_mul_pair_eq_cast_mul q (dist z z') √(c.polynomial_measure_constant c)]
set_option linter.unusedSectionVars false in
theorem FixedPairDecomposition.depth_weight_measure_condition : real_function_measure_condition (c.estimate_of_single_depth_weight g) := fun x y t ht => by
  refine h_arg_9408.le_of_normalized_limits (u := fun q => (1 - t) * c.pairing_bound_of_filtration_level hg 0 x q + t * c.pairing_bound_of_filtration_level hg 0 y q)
    ((((c.tendsto_single_depth_weight hg x).const_mul (1 - t)).add ((c.tendsto_single_depth_weight hg y).const_mul t)).congr fun q => by
      unfold FixedPairDecomposition.pairing_bound_of_filtration_level; ring)
    (c.tendsto_single_depth_weight hg (exists_iterate_stable_prime_subset x y t)) fun q => ?_
  have h := pairing_measure_condition (c.exists_glued_residue_data g hg q) (subspace_complexity_filtration x q) (subspace_complexity_filtration y q) t ht
  rw [← filtration_geodesic x y q ht] at h
  simp only [FixedPairDecomposition.pairing_bound_of_filtration_level, matrix_family_pairing_comm _ (c.exists_glued_residue_data g hg q)]
  linarith
theorem FixedPairDecomposition.recursive_weight_estimate (z z' : M.F) :
    c.polynomial_measure_constant c' - √(dist z z' ^ 2 + c.polynomial_measure_constant c - 2 * (c.estimate_of_single_depth_weight g z' - c.estimate_of_single_depth_weight g z)) * √(c'.polynomial_measure_constant c') ≤
      c'.estimate_of_single_depth_weight g z' - c'.estimate_of_single_depth_weight g z := by
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (((tendsto_const_nhds.sub
      ((c.tendsto_filtration_difference_quotient hg z z').const_mul 2)).sqrt).mul_const _)) (c'.tendsto_filtration_difference_quotient hg z z') ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have key := h_arg_9408.local_test_le_bilinear_form_sub (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) (c.exists_glued_residue_data g hg q) (c'.exists_glued_residue_data g hg q)
  have e : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) ^ 2 + isi_100 (c.exists_glued_residue_data g hg q) ^ 2 -
      2 * (matrix_family_bilinear_form (subspace_complexity_filtration z' q) (c.exists_glued_residue_data g hg q) - matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q)) =
      q * (dist z z' ^ 2 + c.polynomial_measure_constant c - 2 * (c.pairing_bound_of_filtration_level hg z z' q / q)) := by
    rw [dist_subspace_filtration_sq, c.lifted_square_eq_level_mul hg, FixedPairDecomposition.pairing_bound_of_filtration_level]; field_simp
  rw [e, Real.sqrt_mul hq'.le, c'.glued_residue_norm_eq_sqrt_mul hg, h_arg_9408.sqrt_mul_pair_eq_cast_mul] at key
  rw [le_div_iff₀ hq']
  simp only [FixedPairDecomposition.pairing_bound_of_filtration_level] at key ⊢
  nlinarith [c.glued_residue_pairing_eq hg c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedSiegelFamilyData.weight_sub_le_bilinear (h : 𝔟.polynomial_measure_principle) (h' : h_loc_9128.polynomial_measure_principle) (z : M.F) :
    𝔟.estimate_of_single_depth_weight g z - h_loc_9128.estimate_of_single_depth_weight g z ≤ isi_100 z * √(𝔟.exi_111 + h_loc_9128.exi_111 - 2 * (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
  refine h_arg_9408.le_of_normalized_limits (((𝔟.tendsto_single_depth_weight hg z).sub (h_loc_9128.tendsto_single_depth_weight hg z)).congr
    fun q => (sub_div _ _ _).symm) (h_arg_9408.tendsto_neg_slope _) fun q => ?_
  have R := glued_model_monotone (M := M) hg q
  have blo_104 : dist (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) (Mri_100.algebraic_independent_of_adjoin_eq_top (h_loc_9128.exists_glued_residue_data g q)) ≤
      √q * √(𝔟.exi_111 + h_loc_9128.exi_111 - 2 * (𝔟.log_quadratic_bound h_loc_9128).exi_111) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_symm_integral, Mri_100.sq_eq_val, Mri_100.sq_eq_val, Mri_100.bilinear_residual_eq_val_inf]
    nlinarith [R.val_eq 𝔟, R.val_eq h_loc_9128, R.paired_model_measure_bound 𝔟 h_loc_9128]
  have hq := pairing_mixed_sub_le (subspace_complexity_filtration z q) (subspace_complexity_filtration 0 q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) (Mri_100.algebraic_independent_of_adjoin_eq_top (h_loc_9128.exists_glued_residue_data g q))
  rw [show dist (subspace_complexity_filtration z q) (subspace_complexity_filtration (0 : M.F) q) = √q * isi_100 z from dist_filtration_eq_sqrt_mul z 0 q] at hq
  have := mul_le_mul_of_nonneg_left blo_104 (mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (matrix_norm_nonneg z))
  linarith [h_arg_9408.sqrt_mul_pair_eq_cast_mul q (isi_100 z) √(𝔟.exi_111 + h_loc_9128.exi_111 - 2 * (𝔟.log_quadratic_bound h_loc_9128).exi_111)]
theorem matrix_action_weight_le (c : FixedPairDecomposition M) (z : M.F) (R : ℕ) (hz : is_bounded_integral_filtration z R) :
    limUnder cofinite (fun s : K => matrix_family_bilinear_form z (c.exi_113 (s, 1))) ≤ c.matrix_action_weight g z R ∧
      c.matrix_action_weight g z R ≤ matrix_family_bilinear_form z (c.exi_113 (-g 0 1, g 0 0)) := by
  rw [← c.estimate_eq_of_bounded_filtration hg hz]
  obtain ⟨r, hr⟩ := c.exists_cofinite_pairing_limit z
  have h0 : c.estimate_of_single_depth_weight g 0 = 0 := tendsto_nhds_unique (c.tendsto_single_depth_weight hg 0) (by simp)
  refine ⟨((tendsto_affine_chart_cofinite (F := fun p => matrix_family_bilinear_form z (c.exi_113 p)) hr).limUnder_eq).trans_le ?_, c.depth_weight_le_pairing hg z⟩
  have := c.estimate_add_limit_le_translate hg 0 z hr
  rwa [h0, zero_add, binary_sum_comm, Mri_100.zero_eq_mk_zero, Mri_100.add_const_eq_scalar_action, Mri_100.scalar_action_zero] at this
end PolynomialMatrixMethods
end weighted_atlas_transform
end Ari_102
