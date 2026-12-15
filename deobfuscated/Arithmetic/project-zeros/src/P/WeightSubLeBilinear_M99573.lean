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
  rw [MeasureDifferentiation.filtration_degree_eq_integral_2 hf, MeasureDifferentiation.filtration_degree_eq_integral_2 hg,
    MeasureDifferentiation.filtration_degree_eq_integral_2 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end h_arg_13295

variable {K : Type} [Field K] [Infinite K] {Λ : ThresholdIndexedPath K} {M : Fin_101.{0} K}

namespace GeneratorPreservingMap
variable {j : ℕ} {s : OnePoint K} {c : CoreHypotheses M} {F : IterateGrowthBounds Λ M →o M.Sub Unit} (hF : GeneratorPreservingMap j s c F)
include hF

private theorem iterated_generator_independence (y : M.F) (i : ℕ) (𝔟 : SaturatedSiegelFamilyData M) (h : 𝔟.polynomial_measure_principle) :
    IterateGrowthBounds.estimate_of_single_depth_weight s y (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) - IterateGrowthBounds.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h))) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [ThresholdIndexedPath.Q, pow_add]; push_cast; ring
  have aev_102 : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.re_quadratic_form_pos j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit u = c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit u := fun u =>
    Mri_100.ext (funext fun a => hF.submodule_value_smul_pow i (u.step a))
  have key := SaturatedSiegelFamilyData.transformed_action_estimate (interpolation_bound_of_height (Λ.coordinate_derivative_of_simple_root (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [smul_z, ← aev_102, scaled_core_coordinate, ← aev_102, hd, Fin_101.MeasurePreservingSubmoduleMap.action_smul, ← smul_metric_cone_box, matrix_family_bilinear_form_smul_right] at key
  rw [IterateGrowthBounds.single_depth_weight_gen, IterateGrowthBounds.single_depth_weight_gen, SaturatedSiegelFamilyData.backward_orbit_weight_1, SaturatedSiegelFamilyData.backward_orbit_weight_1, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.re_quadratic_form_pos (j + i)), backward_orbit_subspace, mul_comm]
  exact key

theorem adjoint_translation_comparison (y : M.F) (x : IterateGrowthBounds Λ M) : IterateGrowthBounds.estimate_of_single_depth_weight s y x - IterateGrowthBounds.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) x ≤
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F x)) (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := isi_100 y + isi_100 z + isi_100 w
  have hC : 0 ≤ C := by have := matrix_norm_nonneg y; have := matrix_norm_nonneg z; have := matrix_norm_nonneg w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := mem_growth_lift j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(Con_101.is_term_conditional_prod x (IterateGrowthBounds.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := IterateGrowthBounds.weight_sub_le_bilinear s y x (IterateGrowthBounds.gen Λ (j + i) 𝔟 h)
  have h2 := IterateGrowthBounds.weight_sub_le_bilinear s z (IterateGrowthBounds.gen Λ (j + i) 𝔟 h) x
  have h3 := iterated_generator_independence hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (Mri_100.pairing_le_norm_mul_sqrt (F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(Con_101.is_term_conditional_prod (F (IterateGrowthBounds.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.log_estimate_of_parameter_bounds _ _)).trans_eq (by rw [Con_101.controlled_product_with_indicator_comm])
  rw [Con_101.controlled_product_with_indicator_comm] at h2
  have abv_100 := mul_le_mul_of_nonneg_left h5 (matrix_norm_nonneg w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem weight_sub_le_bilinear (y : M.F) (ξ : TranscendentalParameter Λ M) : TranscendentalParameter.estimate_of_single_depth_weight s y ξ - TranscendentalParameter.estimate_of_single_depth_weight s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    matrix_family_bilinear_form (c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z') (Mri_100.ultraproduct_order_hom_transfer F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.siegel_value_le_of_polynomial_map.adjoint_sub_eq_smul_imaginary_unit y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have h_loc_23674 : ∀ u : M.F, IterateGrowthBounds.estimate_of_single_depth_weight s u (⊥ : IterateGrowthBounds Λ M) = 0 := fun u => by
    rw [← IterateGrowthBounds.relation_bot_eq_bot (Λ := Λ), IterateGrowthBounds.single_depth_eq_pairing, Mri_100.residual_bot, bilinear_form_zero_left]
  have ctop : ∀ u : M.F, IterateGrowthBounds.estimate_of_single_depth_weight s u (⊤ : IterateGrowthBounds Λ M) = u.mul_volume_ball_le_lintegral_of_circle_average := fun u => by
    rw [← IterateGrowthBounds.map_top_unit (Λ := Λ), IterateGrowthBounds.single_depth_eq_pairing, Mri_100.pairing_top_eq]
  have cont : ∀ u : M.F, Continuous fun η : TranscendentalParameter Λ M => TranscendentalParameter.estimate_of_single_depth_weight s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (isi_100 u) fun η η' => by
      linarith [TranscendentalParameter.depth_weight_lipschitz_bound η η' s u]).continuous
  have nonvanishing_on_closed_ball_of_frequently : IsClosed {η : TranscendentalParameter Λ M | TranscendentalParameter.estimate_of_single_depth_weight s y η - TranscendentalParameter.estimate_of_single_depth_weight s z η ≤ matrix_family_bilinear_form w (Mri_100.ultraproduct_order_hom_transfer F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (continuous_bilinear_form_1.comp (continuous_const.prodMk (Mri_100.lipschitz_with_one_pullback F hF.val hF.top).continuous))
  refine nonvanishing_on_closed_ball_of_frequently.closure_subset_iff.2 (fun η hη => ?_) (Mri_100.dense_finite_range_filtrations ξ)
  have e : matrix_family_bilinear_form w (Mri_100.ultraproduct_order_hom_transfer F hF.val hF.top η) = Mri_100.filtration_degree (fun x => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (F x)) w) η := by
    rw [matrix_family_pairing_comm, Mri_100.bilinear_filtration_degree]; simp only [Mri_100.filtration_degree, Mri_100.map_filtration_step, hF.top]
  simp only [Set.mem_ofPred_eq, TranscendentalParameter.estimate_of_single_depth_weight, e]
  refine filtration_degree_difference_bound (h_loc_23674 y) (h_loc_23674 z) (by rw [hF.box_parametrization_bot, Mri_100.residual_bot, bilinear_form_zero_left]) ?_ (hF.adjoint_translation_comparison y) hη
  rw [ctop, ctop, hF.top, Mri_100.pairing_top_eq, Mri_100.filtration_sum_projection, Fin_101.MeasurePreservingSubmoduleMap.projection_coloring_unit_invariant, Mri_100.residue_weight_eq_succ, Mri_100.residue_weight_eq_succ,
    c.adj_100.mul_volume_ball_le_lintegral_of_circle_average]
  ring
end GeneratorPreservingMap

end weighted_atlas_transform.PolynomialDistribution_1
end Ari_102
