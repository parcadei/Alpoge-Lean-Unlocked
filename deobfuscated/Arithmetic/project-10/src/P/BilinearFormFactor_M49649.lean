module

public import P.TendstoNormalizedDepthWeight_M17947
public import P.IdempotentGlueMul_M05482

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem coordinate_filtration_interpolation {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    exists_iterate_stable_prime_subset (coordinate_filtration x) (coordinate_filtration y) t = coordinate_filtration fun j => exists_iterate_stable_prime_subset (x j) (y j) t := by
  simp only [geodesic_eq_weighted_pair _ _ ht, smul_coordinate_filtration, coordinate_filtration_theta_add]

theorem subspace_filtration_scalar_action (z : M.F) (a : ℝ) (q : ℕ) : subspace_complexity_filtration (z.represents_ultralimit_scalar_action a) q = (subspace_complexity_filtration z q).represents_ultralimit_scalar_action a := by
  ext1
  funext b
  simp only [Mri_100.shift_step, step_eq_sum_shifted_steps, sub_right_comm]

namespace SaturatedSiegelFamilyData
variable (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_weight_translation (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrix_weight g (z.represents_ultralimit_scalar_action a) q = 𝔟.matrix_weight g z q + a * 𝔟.exi_111 * q := by
  rw [matrix_weight, matrix_weight, subspace_filtration_scalar_action, Mri_100.pairing_translate_left, Mri_100.residual_total_eq_val, Fin_101.val_eq_ratio_multiplier, 𝔟.rank_glued_eq_mul hg]
  ring

theorem bilinear_form_factor (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrix_weight g z q = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z * q := by
  rw [matrix_weight, glue_const S hg, product_filtration_formula, subspace_complexity_filtration, subspace_complexity_filtration, coordinate_pairing_eq_sum, coordinate_pairing_eq_sum, ← Finset.sum_sub_distrib]
  simp [Mri_100.pairing_translate_left, matrix_family_pairing_comm z, mul_comm]

theorem matrix_scale_weight_mono (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.matrix_scale_weight g q z a ≤ 𝔟.matrix_scale_weight g q z' a :=
  Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_left _ (submodule_family_sum_mono fun _ => h _))

theorem matrix_weight_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrix_weight g z q ≤ 𝔟.matrix_weight g z' q := by
  rw [← sub_nonneg, matrix_weight_sub]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.matrix_scale_weight_mono q h a)

theorem matrix_weight_difference_le (h_loc_701 : h_loc_9128 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_loc_9128.matrix_weight g z' q - h_loc_9128.matrix_weight g z q ≤ 𝔟.matrix_weight g z' q - 𝔟.matrix_weight g z q := by
  rw [matrix_weight_sub, matrix_weight_sub]
  refine integral_mono (h_loc_9128.integrable_scale_weight_sub g q z' z) (𝔟.integrable_scale_weight_sub g q z' z) fun a => ?_
  have le := Con_101.rel_monotone_left (inf_le_inf_left (𝔟.exists_glued_residue_data g q) ((submodule_family_sum_mono fun _ => h _ :
    (subspace_complexity_filtration z q).step a ≤ (subspace_complexity_filtration z' q).step a))) (h_loc_9128.exists_glued_residue_data g q)
  simp only [Con_101.rel, inf_right_comm _ _ (h_loc_9128.exists_glued_residue_data g q), inf_eq_right.2 (glued_residue_data_le h_loc_701 g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem matrix_weight_smul_invariant {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrix_weight g' z q = 𝔟.matrix_weight g z q := by
  have step : ∀ (y : M.F) b, 𝔟.matrix_scale_weight g' q y b = 𝔟.matrix_scale_weight g q y b := fun y b =>
    𝔟.matrix_bound_eq_of_change hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [glued_residue_error, step]

theorem rank_preserving_map_weight {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrix_weight g (Fin_101.map_mem_cone_of_maps_generators φ hφ z) q = 𝔟.matrix_weight g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).matrix_scale_weight g q (Fin_101.map_mem_cone_of_maps_generators φ hφ y) b = 𝔟.matrix_scale_weight g q y b := fun y b =>
    𝔟.finite_rank_multiplier_bound φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = Fin_101.map_mem_cone_of_maps_generators φ hφ 0 := (Mri_100.ultraproduct_transfer_const _ _ _ 0).symm
  simp only [glued_residue_error, zero, step]

theorem matrix_weight_translate (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).matrix_scale_weight (projective_point_matrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [matrix_scale_weight, matrix_bound_eq_residue_sum]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [Mri_100.smul_step_bounds (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem matrix_weight_level_scaling (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrix_weight (projective_point_matrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrix_weight (projective_point_matrix (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrable_scale_weight_sub (projective_point_matrix (Λ.up 1 s)) m z 0
  rw [glued_residue_error, ← MetricCone.smul_zero_1 (X := M.F) (Λ.q : ℝ≥0)]
  simp only [matrix_weight_translate, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m z a - 𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m 0 a,
    ← glued_residue_error]
  simp

theorem depth_estimate_invariant {N : Fin_101.{0} K} {𝔠 : SaturatedSiegelFamilyData N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrix_weight g' z' q = 𝔟.matrix_weight g z q + m * q) :
    𝔠.estimate_of_single_depth_weight g' z' = 𝔟.estimate_of_single_depth_weight g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_normalized_depth_weight hg' z') (((𝔟.tendsto_normalized_depth_weight hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem minor_rank_le_diagonal : 𝔟.exi_111 ≤ M.paired_integrals_eq_diagonal := by
  rw [← 𝔟.fiber_rank_eq (p := (1, 0)) (by simp)]
  exact Fin_101.subspace_measure_strict_mono.monotone le_top

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
