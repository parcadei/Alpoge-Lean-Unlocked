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
  rw [subspace_complexity_filtration, subspace_complexity_filtration, coordinate_filtration_theta_add]; simp only [Mri_100.scalar_action_add_left]
theorem dist_subspace_filtration_sq (z z' : M.F) (q : ℕ) : dist (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_filtration_eq_sqrt_mul_1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem filtration_geodesic (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    subspace_complexity_filtration (exists_iterate_stable_prime_subset z z' t) q = exists_iterate_stable_prime_subset (subspace_complexity_filtration z q) (subspace_complexity_filtration z' q) t := by
  rw [subspace_complexity_filtration, subspace_complexity_filtration, subspace_complexity_filtration, coordinate_filtration_interpolation _ _ ht]; congr 1; funext i
  exact map_geodesic (Mri_100.isometry_scalar_action ((i : ℕ) : ℝ)) z z' ht
theorem FixedPairDecomposition.theta_level_independent_of_point {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.exi_113 p).exists_computable_theta_level = (c.exi_113 p').exists_computable_theta_level := by
  refine Mri_100.mee_100 _ fun a => ?_
  rw [Mri_100.measure_ici_eq_step]
  show Fin_101.eta_100 ((c.step a).exi_113 p') = Fin_101.eta_100 ((c.step a).exi_113 p)
  rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp', SaturatedSiegelFamilyData.fiber_rank_eq _ hp]
theorem FixedPairDecomposition.algebraic_independence_coefficient_bound_nonneg : 0 ≤ c.coefficient_bound_of_algebraic_independence := integral_nonneg fun a => (c.step a).algebraic_independence_coefficient_bound_nonneg
include hg
theorem SaturatedSiegelFamilyData.tendsto_single_depth_weight (z : M.F) : Tendsto (fun q : ℕ => (matrix_family_bilinear_form (subspace_complexity_filtration z q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q)) -
    matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exists_glued_residue_data g q))) / q) atTop (𝓝 (𝔟.estimate_of_single_depth_weight g z)) := 𝔟.tendsto_normalized_depth_weight hg z
theorem FixedPairDecomposition.tendsto_single_depth_weight (z : M.F) : Tendsto (fun q : ℕ => (matrix_family_bilinear_form (subspace_complexity_filtration z q) (c.exists_glued_residue_data g hg q) -
    matrix_family_bilinear_form (subspace_complexity_filtration (0 : M.F) q) (c.exists_glued_residue_data g hg q)) / q) atTop (𝓝 (c.estimate_of_single_depth_weight g z)) :=
  (c.normalized_weight_tendsto hg z).congr fun q => by rw [integral_div, ← (c.glued_residue_error hg z q).2]
theorem SaturatedSiegelFamilyData.estimate_eq_of_bounded_filtration {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : 𝔟.estimate_of_single_depth_weight g z = 𝔟.matrix_action_weight g z R := 𝔟.depth_weight_eq_matrix_action_weight hg hz
theorem FixedPairDecomposition.estimate_eq_of_bounded_filtration {z : M.F} {R : ℕ} (hz : is_bounded_integral_filtration z R) : c.estimate_of_single_depth_weight g z = c.matrix_action_weight g z R := by
  unfold FixedPairDecomposition.estimate_of_single_depth_weight FixedPairDecomposition.matrix_action_weight; congr 1; funext a; rw [(c.step a).depth_weight_eq_matrix_action_weight hg hz]
theorem SaturatedSiegelFamilyData.depth_weight_eq_interval_integral (z : M.F) :
    𝔟.estimate_of_single_depth_weight g z = ∫ θ in (0 : ℝ)..1, 𝔟.estimate_of_single_depth_weight g ((z.represents_ultralimit_scalar_action θ).modular_transition 1 0 one_pos) := 𝔟.estimate_eq_integral_scaled_weight hg z
theorem SaturatedSiegelFamilyData.scaled_depth_weight_lower_bound : 𝔟.estimate_of_single_depth_weight g 0 = 0 := 𝔟.depth_weight_zero hg
theorem SaturatedSiegelFamilyData.depth_weight_translate (z : M.F) (a : ℝ) : 𝔟.estimate_of_single_depth_weight g (z.represents_ultralimit_scalar_action a) = 𝔟.estimate_of_single_depth_weight g z + a * 𝔟.exi_111 :=
  𝔟.depth_estimate_invariant hg hg (m := a * 𝔟.exi_111) fun q => by rw [𝔟.matrix_weight_translation hg]
theorem SaturatedSiegelFamilyData.residual_bilinear_identity (S : M.Sub Unit) (z : M.F) : (SaturatedSiegelFamilyData.const S).estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z := by
  simpa [SaturatedSiegelFamilyData.depth_weight_zero _ hg] using SaturatedSiegelFamilyData.depth_estimate_invariant (SaturatedSiegelFamilyData.const S) (𝔠 := SaturatedSiegelFamilyData.const S) hg hg (z := 0) (z' := z)
    (m := matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) z) fun q => by rw [SaturatedSiegelFamilyData.bilinear_form_factor hg, SaturatedSiegelFamilyData.matrix_weight_zero, zero_add]
theorem SaturatedSiegelFamilyData.single_depth_estimate_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' := 𝔟.depth_weight_mono hg h
theorem SaturatedSiegelFamilyData.depth_weight_difference_le (h_loc_701 : h_loc_9128 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.estimate_of_single_depth_weight g z - h_loc_9128.estimate_of_single_depth_weight g z ≤ 𝔟.estimate_of_single_depth_weight g z' - h_loc_9128.estimate_of_single_depth_weight g z' := by
  have t := fun (𝔞 : SaturatedSiegelFamilyData M) (y : M.F) => 𝔞.tendsto_normalized_depth_weight hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t h_loc_9128 z)) ((t 𝔟 z').sub (t h_loc_9128 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [SaturatedSiegelFamilyData.matrix_weight_difference_le 𝔟 h_loc_9128 (g := g) h_loc_701 h q]) q.cast_nonneg
theorem SaturatedSiegelFamilyData.estimate_invariant {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.estimate_of_single_depth_weight g' z = 𝔟.estimate_of_single_depth_weight g z := by
  simpa using 𝔟.depth_estimate_invariant hg hg' (m := 0) fun q => by simp [𝔟.matrix_weight_smul_invariant hg hg' h z q]
theorem SaturatedSiegelFamilyData.bilinear_form_eval_step {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.estimate_of_single_depth_weight g z = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (𝔟.exi_113 (matrix_coordinate_pair g))) z := by
  have hp : matrix_coordinate_pair g ≠ 0 := fun h => hg (by
    simp only [matrix_coordinate_pair, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.represents_ultralimit_scalar_action a :=
    ⟨z.represents_ultralimit_scalar_action (-a), by rw [Mri_100.shift_shift_1, neg_add_cancel, Mri_100.scalar_action_zero]⟩
  simp only [Mri_100.shift_step, sub_self] at h₀ h₁
  rw [SaturatedSiegelFamilyData.depth_weight_translate hg 𝔟, 𝔟.unit_filtration_estimate_formula hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), Mri_100.pairing_translate_right, Mri_100.residual_total_eq_val]
  show _ = _ + a * Fin_101.eta_100 (𝔟.exi_113 (matrix_coordinate_pair g)); rw [SaturatedSiegelFamilyData.fiber_rank_eq _ hp]
set_option linter.unusedSectionVars false in
theorem SaturatedSiegelFamilyData.depth_weight_mobius_action (γ : GL (Fin 2) K) (z : M.F) : (𝔟.exists_polynomial_mobius_transform γ).estimate_of_single_depth_weight (g * γ) z = 𝔟.estimate_of_single_depth_weight g z := by
  simp only [SaturatedSiegelFamilyData.estimate_of_single_depth_weight, SaturatedSiegelFamilyData.glued_residue_data_mobius_invariant]
theorem SaturatedSiegelFamilyData.depth_weight_map {N : Fin_101.{0} K} (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (z : M.F) :
    (𝔟.hom φ).estimate_of_single_depth_weight g (Fin_101.map_mem_cone_of_maps_generators φ hφ z) = 𝔟.estimate_of_single_depth_weight g z := by
  simpa using 𝔟.depth_estimate_invariant (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.rank_preserving_map_weight φ hφ z q]
omit hg in
theorem SaturatedSiegelFamilyData.coordinate_derivation_estimates (Λ : ThresholdIndexedPath K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).estimate_of_single_depth_weight (projective_point_matrix s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.estimate_of_single_depth_weight (projective_point_matrix (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (projective_point_matrix t).det ≠ 0 := fun t => by rw [det_projective_point_matrix]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).tendsto_normalized_depth_weight (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.tendsto_normalized_depth_weight (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, SaturatedSiegelFamilyData.matrix_weight_level_scaling]
  push_cast
  field_simp
end PolynomialMatrixMethods
end weighted_atlas_transform
end Ari_102
