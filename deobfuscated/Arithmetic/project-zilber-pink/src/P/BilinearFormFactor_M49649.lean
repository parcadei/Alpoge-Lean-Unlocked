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

private theorem rank_difference_inf_bound {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (blo_104 : J' ≤ J) (hX : X ≤ X') :
    Fin_101.eta_100 (J' ⊓ X') - Fin_101.eta_100 (J' ⊓ X) ≤ Fin_101.eta_100 (J ⊓ X') - Fin_101.eta_100 (J ⊓ X) := by
  have hm := Fin_101.weight_sup_add_weight_inf (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 blo_104, inf_eq_left.2 hX] at hm
  linarith [Fin_101.subspace_measure_strict_mono.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' blo_104))]

theorem coordinate_filtration_interpolation {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    exists_iterate_stable_prime_subset (coordinate_filtration x) (coordinate_filtration y) t = coordinate_filtration fun j => exists_iterate_stable_prime_subset (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (coordinate_filtration u) (coordinate_filtration v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← coordinate_dist_sq_eq_sum, Real.sqrt_sq dist_nonneg]
  refine (eq_segment_point_of_dist_le ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, dist_interpolate_1 _ _ ht, dist_segment_right_1 _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem subspace_filtration_scalar_action (z : M.F) (a : ℝ) (q : ℕ) : subspace_complexity_filtration (z.represents_ultralimit_scalar_action a) q = (subspace_complexity_filtration z q).represents_ultralimit_scalar_action a :=
  Mri_100.ext (funext fun b => by simp only [Mri_100.shift_step, step_eq_sum_shifted_steps, sub_right_comm])

namespace SaturatedSiegelFamilyData
variable (𝔟 h_loc_9128 : SaturatedSiegelFamilyData M) {g : Matrix (Fin 2) (Fin 2) K}

theorem matrix_weight_translation (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrix_weight g (z.represents_ultralimit_scalar_action a) q = 𝔟.matrix_weight g z q + a * 𝔟.exi_111 * q := by
  simp only [matrix_weight, subspace_filtration_scalar_action, Mri_100.pairing_translate_left, Mri_100.residual_total_eq_val, Fin_101.val_eq_ratio_multiplier, 𝔟.rank_glued_eq_mul hg]
  ring

theorem bilinear_form_factor (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrix_weight g z q = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z * q := by
  simp [matrix_weight, SaturatedSiegelFamilyData.glue_const S hg, product_filtration_formula, subspace_complexity_filtration, coordinate_pairing_eq_sum, ← Finset.sum_sub_distrib, Mri_100.pairing_translate_left,
    matrix_family_pairing_comm z]
  ring

theorem matrix_scale_weight_mono (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.matrix_scale_weight g q z a ≤ 𝔟.matrix_scale_weight g q z' a :=
  Fin_101.subspace_measure_strict_mono.monotone (inf_le_inf_left _ (submodule_family_sum_mono fun _ => h _))

theorem matrix_weight_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrix_weight g z q ≤ 𝔟.matrix_weight g z' q := by
  rw [← sub_nonneg, matrix_weight_sub]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.matrix_scale_weight_mono q h a)

theorem matrix_weight_difference_le (h_loc_701 : h_loc_9128 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    h_loc_9128.matrix_weight g z' q - h_loc_9128.matrix_weight g z q ≤ 𝔟.matrix_weight g z' q - 𝔟.matrix_weight g z q := by
  rw [matrix_weight_sub, matrix_weight_sub]
  exact integral_mono (integrable_scale_weight_sub ..) (integrable_scale_weight_sub ..) fun a =>
    rank_difference_inf_bound (SaturatedSiegelFamilyData.glued_residue_data_le h_loc_701 g q) (submodule_family_sum_mono fun _ => h _)

theorem matrix_weight_smul_invariant {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrix_weight g' z q = 𝔟.matrix_weight g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [glued_residue_error, matrix_scale_weight, 𝔟.matrix_bound_eq_of_change hg hg' h q (hX _ _)]

theorem rank_preserving_map_weight {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrix_weight g (Fin_101.map_mem_cone_of_maps_generators φ hφ z) q = 𝔟.matrix_weight g z q := by
  rw [← sub_zero ((𝔟.hom φ).matrix_weight g _ q), ← (𝔟.hom φ).matrix_weight_zero g q, ← Fin_101.cone_map_zero φ hφ,
    matrix_weight_sub, glued_residue_error]
  congr 1 with b
  exact congrArg₂ _ (𝔟.finite_rank_multiplier_bound φ hφ g q _) (𝔟.finite_rank_multiplier_bound φ hφ g q _)

theorem matrix_weight_translate (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).matrix_scale_weight (projective_point_matrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.matrix_scale_weight (projective_point_matrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [matrix_scale_weight, 𝔟.matrix_bound_eq_residue_sum Λ s m, Mri_100.smul_step_bounds (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem matrix_weight_level_scaling (Λ : ThresholdIndexedPath K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrix_weight (projective_point_matrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrix_weight (projective_point_matrix (Λ.up 1 s)) z m) := by
  set g' := projective_point_matrix (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.matrix_scale_weight g' m z b - 𝔟.matrix_scale_weight g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrable_scale_weight_sub g' m z 0
  have key : ∀ a, (𝔟.pull Λ).matrix_scale_weight (projective_point_matrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).matrix_scale_weight (projective_point_matrix s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, MetricCone.smul_zero_1] using congrArg₂ (· - ·) (𝔟.matrix_weight_translate Λ s m z a) (𝔟.matrix_weight_translate Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [glued_residue_error, glued_residue_error]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem depth_estimate_invariant {N : Fin_101.{0} K} {𝔠 : SaturatedSiegelFamilyData N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrix_weight g' z' q = 𝔟.matrix_weight g z q + m * q) :
    𝔠.estimate_of_single_depth_weight g' z' = 𝔟.estimate_of_single_depth_weight g z + m := by
  refine tendsto_nhds_unique (𝔠.tendsto_normalized_depth_weight hg' z') (((𝔟.tendsto_normalized_depth_weight hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem minor_rank_le_diagonal : 𝔟.exi_111 ≤ M.paired_integrals_eq_diagonal := by
  simpa [Fin_101.rank_top_eq_card, 𝔟.rank_glued_eq_mul (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    Fin_101.subspace_measure_strict_mono.monotone (le_top : 𝔟.exists_glued_residue_data 1 1 ≤ ⊤)

end SaturatedSiegelFamilyData
end weighted_atlas_transform
end Ari_102
