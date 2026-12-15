module

public import P.ExistsBoundedLocalIdealExpansion_M68084
public import P.EstimateAddLimitLeTranslate_M77331
public import P.LintegralWeightedMeasureLe_M36691

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialDistribution_1

section h_arg_13295
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_degree_difference_bound {f g k : L → ℝ} (pair_eq_code_of_equality : f ⊥ = 0) (symmetric_shear_conjugation : g ⊥ = 0) (com_109 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : Mri_100 L} (hx : (Set.range x.step).Finite) :
    Mri_100.filtration_degree f x - Mri_100.filtration_degree g x ≤ Mri_100.filtration_degree k x := by
  have hf := MeasureDifferentiation.integrable_step_sub_indicator_1 pair_eq_code_of_equality hx
  have hg := MeasureDifferentiation.integrable_step_sub_indicator_1 symmetric_shear_conjugation hx
  have hk := MeasureDifferentiation.integrable_step_sub_indicator_1 com_109 hx
  rw [MeasureDifferentiation.filtration_degree_eq_integral_2 hf, MeasureDifferentiation.filtration_degree_eq_integral_2 hg, MeasureDifferentiation.filtration_degree_eq_integral_2 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end h_arg_13295

variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

private theorem iterated_generator_independence (y : M.F) (i : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    IterateGrowthBounds.estimate_of_single_depth_weight s y (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) - IterateGrowthBounds.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h))) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.re_quadratic_form_pos j).ne'
    rw [← mul_smul]
    congr 1
    simp only [ThresholdIndexedPath.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have siegel_value_le_of_polynomial_map : ∀ w, (c.smul (Λ.q ^ i)).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit w = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit w := fun w =>
    Mri_100.ext (funext fun a => hF.submodule_value_smul_pow i _)
  have count := 𝔟.transformed_action_estimate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [siegel_value_le_of_polynomial_map, smul_z, scaled_core_coordinate, scale, scale, Fin_101.MeasurePreservingSubmoduleMap.adjoint_sub_eq_smul_imaginary_unit, Mri_100.filtration_map_smul_1, ← smul_metric_cone_box, matrix_family_bilinear_form_smul_right] at count
  rw [IterateGrowthBounds.single_depth_weight_gen, IterateGrowthBounds.single_depth_weight_gen, hF.gen, SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.re_quadratic_form_pos _))]
  exact count

theorem adjoint_translation_comparison (y : M.F) (x : IterateGrowthBounds Λ M) : IterateGrowthBounds.estimate_of_single_depth_weight s y x - IterateGrowthBounds.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) x ≤
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F x)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (Con_101.le_of_dense_bound (mem_growth_lift j)
    (f := fun x => IterateGrowthBounds.estimate_of_single_depth_weight s y x - IterateGrowthBounds.estimate_of_single_depth_weight s z x - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < isi_100 y + isi_100 z + isi_100 w + 1 := by linarith [matrix_norm_nonneg y, matrix_norm_nonneg z, matrix_norm_nonneg w]
    refine ⟨(ε / (isi_100 y + isi_100 z + isi_100 w + 1)) ^ 2, by positivity, fun x' mab_100 => ?_⟩
    have root : √(Con_101.is_term_conditional_prod x x') ≤ ε / (isi_100 y + isi_100 z + isi_100 w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, mab_100.le⟩
    have h₁ := IterateGrowthBounds.weight_sub_le_bilinear s y x x'
    have h₂ := IterateGrowthBounds.weight_sub_le_bilinear s z x' x
    have h₃ := (abs_le.1 (Mri_100.pairing_le_norm_mul_sqrt (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.log_estimate_of_parameter_bounds x x')) (matrix_norm_nonneg w)
    rw [Con_101.controlled_product_with_indicator_comm] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (Con_101.is_term_conditional_prod x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.iterated_generator_independence y i 𝔟 h)

theorem weight_sub_le_bilinear (y : M.F) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s y ξ - TranscendentalParameter.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') (Mri_100.ultraproduct_order_hom_transfer F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (TranscendentalParameter.estimate_of_single_depth_weight s u : TranscendentalParameter Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨isi_100 u, matrix_norm_nonneg u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (TranscendentalParameter.depth_weight_lipschitz_bound ξ η s u)).continuous
  refine Mri_100.dense_finite_range_filtrations.induction (P := fun ξ => TranscendentalParameter.estimate_of_single_depth_weight s y ξ - TranscendentalParameter.estimate_of_single_depth_weight s z ξ ≤
    matrix_family_bilinear_form w (Mri_100.ultraproduct_order_hom_transfer F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (continuous_bilinear_form_1.comp (continuous_const.prodMk (Mri_100.lipschitz_with_one_pullback F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, IterateGrowthBounds.estimate_of_single_depth_weight s u (⊤ : IterateGrowthBounds Λ M) = u.mul_volume_ball_le_lintegral_of_circle_average := fun u => by rw [← IterateGrowthBounds.map_top_unit, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
  have bot : ∀ u : M.F, IterateGrowthBounds.estimate_of_single_depth_weight s u (⊥ : IterateGrowthBounds Λ M) = 0 := fun u => by
    rw [← IterateGrowthBounds.relation_bot_eq_bot, IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_bot, bilinear_form_zero_left]
  have valuation_matrix_of_block_normal_form : y.mul_volume_ball_le_lintegral_of_circle_average = z.mul_volume_ball_le_lintegral_of_circle_average + w.mul_volume_ball_le_lintegral_of_circle_average := by
    have law : (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := by rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, Fin_101.MeasurePreservingSubmoduleMap.adjoint_preserves_theta_level, Mri_100.mul_volume_ball_le_lintegral_of_circle_average]
    rw [hw, Mri_100.filtration_sum_projection, (c.adj_100.smul _).mul_volume_ball_le_lintegral_of_circle_average, law]
    ring
  have le := filtration_degree_difference_bound (k := fun x => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F x)) w) (bot y) (bot z)
    (by rw [hF.box_parametrization_bot, Mri_100.residual_bot, bilinear_form_zero_left]) (by rw [top, top, hF.top, Mri_100.pairing_top_eq, valuation_matrix_of_block_normal_form, add_sub_cancel_left])
    (hF.adjoint_translation_comparison y) hξ
  rw [matrix_family_pairing_comm, Mri_100.bilinear_filtration_degree]
  simpa only [TranscendentalParameter.estimate_of_single_depth_weight, Mri_100.filtration_degree, Mri_100.map_filtration_step, hF.top] using le
end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
