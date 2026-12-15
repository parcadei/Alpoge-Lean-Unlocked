module
public import P.FiniteCoordinateAction_M81204

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] {I₀ : Finset prime_measure_index} {g : residue_coordinate_space}

private theorem bounded_parameter_set_closed_convex : NonemptyClosedConvexSet {y : W.M.F | bou_100 (fin_110 I₀) y} :=
  BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)).1 (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)).2

private theorem coordinate_projection_combination_eq_zero (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) (θ : ℝ≥0) :
    θ • (g • finite_coordinate_element W I₀) ⊞₂ θ • witt_lift_matrix_condition W (fin_110 I₀) = 0 := by
  have h : witt_lift_matrix_condition W (fin_110 I₀) ⊞₂ g • finite_coordinate_element W I₀ = 0 := coordinate_projection_action_pairing hg
  rw [← smul_metric_cone_box, binary_sum_comm, h, MetricCone.smul_zero_1]

private theorem finite_coordinate_projection_smul (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) (θ : ℝ≥0) :
    HomogeneousEliminationData (θ • (g • finite_coordinate_element W I₀)) (θ • witt_lift_matrix_condition W (fin_110 I₀)) u := by
  have h : matrix_family_bilinear_form u (witt_lift_matrix_condition W (fin_110 I₀)) + matrix_family_bilinear_form u (g • finite_coordinate_element W I₀) = 0 := finite_coordinate_action hg hu
  show matrix_family_bilinear_form u (θ • (g • finite_coordinate_element W I₀)) + matrix_family_bilinear_form u (θ • witt_lift_matrix_condition W (fin_110 I₀)) = 0
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right]
  calc (θ : ℝ) * matrix_family_bilinear_form u (g • finite_coordinate_element W I₀) + θ * matrix_family_bilinear_form u (witt_lift_matrix_condition W (fin_110 I₀))
      = θ * (matrix_family_bilinear_form u (witt_lift_matrix_condition W (fin_110 I₀)) + matrix_family_bilinear_form u (g • finite_coordinate_element W I₀)) := by ring
    _ = 0 := by rw [h, mul_zero]

theorem measure_threshold_condition.indexed_presentation_of_dist_le {η r : ℝ} {u u' : W.M.F} (hu : measure_threshold_condition I₀ η u) (h : dist u u' ≤ r) : measure_threshold_condition I₀ (η + r) u' := by
  unfold measure_threshold_condition at hu ⊢
  calc dist u' (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u') ≤ dist u' (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := dist_proj_le bounded_parameter_set_closed_convex u' (proj_mem bounded_parameter_set_closed_convex u)
    _ ≤ dist u' u + dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := dist_triangle _ _ _
    _ ≤ η + r := by rw [dist_comm] at h; linarith

theorem measure_threshold_condition.uniformization_distance_bound {η : ℝ} {u : W.M.F} (hu : measure_threshold_condition I₀ η u) (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) :
    dist (g • u) u ≤ 2 * η := by
  have hp : bou_100 (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := proj_mem bounded_parameter_set_closed_convex u
  have hgp : g • filtration_level_condition_bounded_filtration_map (fin_110 I₀) u = filtration_level_condition_bounded_filtration_map (fin_110 I₀) u := hp g hg
  unfold measure_threshold_condition at hu
  calc dist (g • u) u ≤ dist (g • u) (g • filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) + dist (g • filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) u := dist_triangle _ _ _
    _ = dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) + dist (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) u := by rw [_root_.dist_smul, hgp]
    _ ≤ 2 * η := by rw [dist_comm (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) u]; linarith

theorem dist_translate_scaled_coordinate (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u u' : W.M.F} (hu : bou_100 (fin_110 I₀) u)
    (hu' : bou_100 (fin_110 I₀) u') (θ : ℝ≥0) :
    dist (u ⊞₂ θ • (g • finite_coordinate_element W I₀)) (u' ⊞₂ θ • (g • finite_coordinate_element W I₀)) = dist u u' := by
  exact HomogeneousEliminationData.dist_translate_scaled_sum (coordinate_projection_combination_eq_zero hg θ) (finite_coordinate_projection_smul hg hu θ) (finite_coordinate_projection_smul hg hu' θ)

theorem mid_add_common_shift (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u u' : W.M.F} (hu : bou_100 (fin_110 I₀) u)
    (hu' : bou_100 (fin_110 I₀) u') (θ : ℝ≥0) :
    mid u u' ⊞₂ θ • (g • finite_coordinate_element W I₀) = mid (u ⊞₂ θ • (g • finite_coordinate_element W I₀)) (u' ⊞₂ θ • (g • finite_coordinate_element W I₀)) := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm : bou_100 (fin_110 I₀) (exists_iterate_stable_prime_subset u u' (1 / 2)) := bounded_parameter_set_closed_convex.convex u hu u' hu' _ ht
  unfold Had_100.mid
  apply eq_segment_point_of_dist_le ht
  · rw [dist_translate_scaled_coordinate hg hu hm, dist_translate_scaled_coordinate hg hu hu', dist_interpolate_1 u u' ht]
  · rw [dist_translate_scaled_coordinate hg hm hu', dist_translate_scaled_coordinate hg hu hu', dist_segment_right_1 u u' ht]

theorem reindex_projection_error_bound (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {η : ℝ} {z y : W.M.F} (hz : measure_threshold_condition I₀ η z)
    (θ : ℝ≥0) :
    matrix_family_bilinear_form (z ⊞₂ θ • (g • finite_coordinate_element W I₀)) y ≤ matrix_family_bilinear_form z y - θ * matrix_family_bilinear_form (witt_lift_matrix_condition W (fin_110 I₀)) y + 2 * η * isi_100 y := by
  have h_loc_8439 : bou_100 (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z) := proj_mem bounded_parameter_set_closed_convex z
  have h_loc_20426 : dist z (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z) ≤ η := hz
  have h1 := pairing_sub_le_dist_mul_norm y (z ⊞₂ θ • (g • finite_coordinate_element W I₀)) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z ⊞₂ θ • (g • finite_coordinate_element W I₀))
  have h2 : dist (z ⊞₂ θ • (g • finite_coordinate_element W I₀)) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z ⊞₂ θ • (g • finite_coordinate_element W I₀)) ≤ η := by
    have := dist_translate_scaled_sum z (θ • (g • finite_coordinate_element W I₀)) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z) (θ • (g • finite_coordinate_element W I₀))
    rw [dist_self, add_zero] at this
    linarith
  have h3 := pairing_box_add_of_opposite y (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z ⊞₂ θ • (g • finite_coordinate_element W I₀)) (θ • witt_lift_matrix_condition W (fin_110 I₀))
  rw [HomogeneousEliminationData.presentation_support_restriction (coordinate_projection_combination_eq_zero hg θ) (finite_coordinate_projection_smul hg h_loc_8439 θ), matrix_family_bilinear_form_smul_right] at h3
  have h4 := pairing_sub_le_dist_mul_norm y (filtration_level_condition_bounded_filtration_map (fin_110 I₀) z) z
  rw [dist_comm] at h4
  have hy0 := matrix_norm_nonneg y
  have h5 := mul_le_mul_of_nonneg_left h2 hy0
  have abv_100 := mul_le_mul_of_nonneg_left h_loc_20426 hy0
  rw [matrix_family_pairing_comm (z ⊞₂ θ • (g • finite_coordinate_element W I₀)) y, matrix_family_pairing_comm z y, matrix_family_pairing_comm (witt_lift_matrix_condition W (fin_110 I₀)) y]
  linarith

theorem exists_projection_action_decomposition {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) :
    ∃ (B : FilteredNilpotentGenerators) (u : W.M.F), B.filtered_generator_condition_1 Z ∧ admissible_parameter u ∧ g • finite_coordinate_element W I₀ = u ⊞₂ B.exi_106 W := by
  obtain ⟨I, hI⟩ := int_109.prime_power_lift_condition_reindex g⁻¹
  have hd : Disjoint I₀ (I \ I₀) := Finset.disjoint_sdiff
  have hU : I₀ ∪ (I \ I₀) = I₀ ∪ I := Finset.union_sdiff_self_eq_union
  have hF : observable_relation (prime_power_lift_condition_reindex g⁻¹ Z) (fin_110 (I₀ ∪ (I \ I₀))) := fun ω ω' h =>
    hI (fun i hi => congrFun h ⟨i, by rw [hU]; exact Finset.mem_union_right _ hi⟩)
  have hIs : (FilteredNilpotentGenerators.extract_weighted_indices (I₀ ∪ (I \ I₀))).Is (fin_110 (I₀ ∪ (I \ I₀))) := FiniteMeasureModels.is_iff_ker_eq.2 rfl
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices (I₀ ∪ (I \ I₀))).filtered_generator_condition_1 (prime_power_lift_condition_reindex g⁻¹ Z) := by
    show (FilteredNilpotentGenerators.extract_weighted_indices (I₀ ∪ (I \ I₀))).exists_complex_lattice_realization ≤ Setoid.ker (prime_power_lift_condition_reindex g⁻¹ Z)
    rw [← hIs]
    intro a b hab
    exact hF a b hab
  have hB' := FiniteMeasureModels.filtered_generator_condition_move hB g
  rw [FiniteMeasureModels.reindex_inv_cancel] at hB'
  obtain ⟨I', hI'⟩ := (FiniteMeasureModels.loc_finite_coordinate_projection (I \ I₀)).prime_power_lift_condition_reindex g
  refine ⟨(FilteredNilpotentGenerators.extract_weighted_indices (I₀ ∪ (I \ I₀))).move g, g • witt_lift_matrix_condition W (fin_110 (I \ I₀)), hB', ⟨I', ?_⟩, ?_⟩
  · exact ((bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection (I \ I₀))).smul g).mono
      (fun ω ω' h => hI' (fun i hi => congrFun h ⟨i, hi⟩))
  · rw [finite_coordinate_union_eq hd, smul_box_add]
    simp only [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.move, FilteredNilpotentGenerators.extract_weighted_indices, mul_one]

end com_125
