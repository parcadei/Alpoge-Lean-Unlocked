module

public import P.ExistsFiniteFiberOffExceptionalSet_M96835
import P.ShiftedStepApply_M38925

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
theorem filtration_add_const (z z' : M.F) (q : ℕ) : subspace_complexity_filtration (z ⊞₂ z') q = subspace_complexity_filtration z q ⊞₂ coordinate_filtration fun _ => z' := by
  simp only [subspace_complexity_filtration, coordinate_filtration_theta_add, Mri_100.scalar_action_add_left]
theorem dist_subspace_filtration_sq (z z' : M.F) (q : ℕ) : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_filtration_eq_sqrt_mul_1, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem filtration_geodesic (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    subspace_complexity_filtration (exists_iterate_stable_prime_subset z z' t) q = exists_iterate_stable_prime_subset (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) t := by
  simp only [subspace_complexity_filtration, coordinate_filtration_interpolation _ _ ht, map_geodesic (Mri_100.isometry_scalar_action _) z z' ht]
theorem FixedPairDecomposition.theta_level_independent_of_point {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.exi_113 p).exists_computable_theta_level = (c.exi_113 p').exists_computable_theta_level :=
  Mri_100.mee_100 _ fun a => (Mri_100.measure_ici_eq_step _ a).trans (((c.step a).fiber_rank_eq hp').trans ((c.step a).fiber_rank_eq hp).symm)
theorem FixedPairDecomposition.algebraic_independence_coefficient_bound_nonneg : 0 ≤ c.coefficient_bound_of_algebraic_independence := integral_nonneg fun a => (c.step a).algebraic_independence_coefficient_bound_nonneg
include hg
theorem SaturatedSiegelFamilyData.tendsto_single_depth_weight (z : M.F) : Tendsto (fun q : ℕ => (matrix_family_bilinear_form (subspace_complexity_filtration z q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) -
    matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))) / q) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := 𝔟.tendsto_normalized_depth_weight hg z
theorem FixedPairDecomposition.tendsto_single_depth_weight (z : M.F) : Tendsto (fun q : ℕ => (matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q) -
    matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) / q) atTop (𝓝 (c.estimate_of_single_depth_weight g z)) := by
  simpa only [(c.glued_residue_error hg z _).2, integral_div] using c.normalized_weight_tendsto hg z
theorem SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : 𝔟.estimate_of_single_depth_weight g z = 𝔟.matrix_action_weight g z R :=
  𝔟.depth_weight_eq_matrix_action_weight hg hz
theorem FixedPairDecomposition.estimate_eq_of_bounded_filtration {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : c.estimate_of_single_depth_weight g z = c.matrix_action_weight g z R := by
  simp only [FixedPairDecomposition.estimate_of_single_depth_weight, FixedPairDecomposition.matrix_action_weight, SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration hg _ hz]
theorem SaturatedSiegelFamilyData.depth_weight_eq_interval_integral (z : M.F) :
    𝔟.estimate_of_single_depth_weight g z = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g ((z.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) := 𝔟.estimate_eq_integral_scaled_weight hg z
theorem SaturatedSiegelFamilyData.scaled_depth_weight_lower_bound : 𝔟.estimate_of_single_depth_weight g 0 = 0 := 𝔟.depth_weight_zero hg
theorem SaturatedSiegelFamilyData.depth_weight_translate (z : M.F) (a : ℝ) : 𝔟.estimate_of_single_depth_weight g (z.represents_ultralimit_scalar_action a) = 𝔟.estimate_of_single_depth_weight g z + a * 𝔟.exi_111 :=
  𝔟.depth_estimate_invariant hg hg (𝔟.matrix_weight_translation hg z a)
theorem SaturatedSiegelFamilyData.residual_bilinear_identity (S : M.Sub Unit) (z : M.F) : (SaturatedSiegelFamilyData.const S).estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z := by
  have := (SaturatedSiegelFamilyData.const S).depth_estimate_invariant hg hg (z := 0) (z' := z) (m := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z) fun q => by
    rw [SaturatedSiegelFamilyData.bilinear_form_factor hg, SaturatedSiegelFamilyData.matrix_weight_zero, zero_add]
  rwa [SaturatedSiegelFamilyData.scaled_depth_weight_lower_bound hg, zero_add] at this
theorem SaturatedSiegelFamilyData.single_depth_estimate_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' :=
  𝔟.depth_weight_mono hg h
theorem SaturatedSiegelFamilyData.depth_weight_difference_le (h_loc_701 : h_loc_9128 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.estimate_of_single_depth_weight g z - h_loc_9128.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' - h_loc_9128.estimate_of_single_depth_weight g z' := by
  have := le_of_tendsto_of_tendsto' ((h_loc_9128.tendsto_normalized_depth_weight hg z').sub (h_loc_9128.tendsto_normalized_depth_weight hg z))
    ((𝔟.tendsto_normalized_depth_weight hg z').sub (𝔟.tendsto_normalized_depth_weight hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.matrix_weight_difference_le h_loc_9128 h_loc_701 h q) q.cast_nonneg
  linarith
theorem SaturatedSiegelFamilyData.estimate_invariant {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.estimate_of_single_depth_weight g' z = 𝔟.estimate_of_single_depth_weight g z := by
  simpa using 𝔟.depth_estimate_invariant hg hg' (m := 0) fun q => by rw [𝔟.matrix_weight_smul_invariant hg hg' h, zero_mul, add_zero]
theorem SaturatedSiegelFamilyData.bilinear_form_eval_step {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z := by
  have rk : Fin_101.eta_100 (𝔟.exi_113 (matrix_coordinate_pair g)) = 𝔟.exi_111 := 𝔟.fiber_rank_eq fun h => hg (by
    rw [matrix_coordinate_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have exists_uniform_model_threshold := 𝔟.unit_filtration_estimate_formula hg (z := z.represents_ultralimit_scalar_action (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.depth_weight_translate hg, Mri_100.pairing_translate_right, Mri_100.residual_total_eq_val, Fin_101.val_eq_ratio_multiplier, rk] at exists_uniform_model_threshold
  exact add_right_cancel exists_uniform_model_threshold
set_option linter.unusedSectionVars false in
theorem SaturatedSiegelFamilyData.depth_weight_mobius_action (γ : GL (Fin 2) K) (z : M.F) : (𝔟.exists_polynomial_mobius_transform γ).estimate_of_single_depth_weight (g * γ) z = 𝔟.estimate_of_single_depth_weight g z := by
  simp only [SaturatedSiegelFamilyData.estimate_of_single_depth_weight, SaturatedSiegelFamilyData.glued_residue_data_mobius_invariant]
theorem SaturatedSiegelFamilyData.depth_weight_map {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (z : M.F) :
    (𝔟.hom φ).estimate_of_single_depth_weight g (Fin_101.map_mem_cone_of_maps_generators φ hφ z) = 𝔟.estimate_of_single_depth_weight g z := by
  simpa using 𝔟.depth_estimate_invariant hg hg (m := 0) fun q => by rw [𝔟.rank_preserving_map_weight φ hφ, zero_mul, add_zero]
omit hg in
theorem SaturatedSiegelFamilyData.coordinate_derivation_estimates (Λ : ThresholdIndexedPath K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).estimate_of_single_depth_weight (projective_point_matrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (projective_point_matrix v).det ≠ 0 := fun v => by rw [det_projective_point_matrix]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_normalized_depth_weight (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.tendsto_normalized_depth_weight (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.matrix_weight_level_scaling, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end PolynomialMatrixMethods
end weighted_atlas_transform
end Ari_102
