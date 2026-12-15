module
public import P.ResidueWeightDistBound_M76756

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]
variable {I₀ : Finset prime_measure_index} {G : Subgroup residue_coordinate_space} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : scalar_extension_condition_1 p W.M}

theorem subgroup_weight_mid_concave (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {η : ℝ} {u u' : W.M.F} (hu : measure_threshold_condition I₀ η u)
    (hu' : measure_threshold_condition I₀ η u') (θ : ℝ≥0) :
    (subgroup_residue_weight I₀ G s t w θ u + subgroup_residue_weight I₀ G s t w θ u') / 2 ≤
      subgroup_residue_weight I₀ G s t w θ (mid u u') + 2 * η * (t * isi_100 w) := by
  have hfix : ∀ x : W.M.F, bou_100 (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) x) := fun x =>
    (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).1 (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).2 x).1
  set v := filtration_level_condition_bounded_filtration_map (fin_110 I₀) u with h_arg_12360
  set v' := filtration_level_condition_bounded_filtration_map (fin_110 I₀) u' with h_arg_7570
  have wed_100 : bou_100 (fin_110 I₀) v := hfix u
  have hv' : bou_100 (fin_110 I₀) v' := hfix u'
  have hm : bou_100 (fin_110 I₀) (mid v v') :=
    (BoxCone.clo_100 (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).1 (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).2).convex v wed_100 v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • finite_coordinate_element W I₀ = mid (v ⊞₂ θ • finite_coordinate_element W I₀) (v' ⊞₂ θ • finite_coordinate_element W I₀) := by
    have := mid_add_common_shift (W := W) (hG 1 G.one_mem) wed_100 hv' θ
    simpa only [one_smul] using this
  have hc := residue_subgroup_measure_condition (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • finite_coordinate_element W I₀)
    (v' ⊞₂ θ • finite_coordinate_element W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (subgroup_residue_weight I₀ G s t w θ v + subgroup_residue_weight I₀ G s t w θ v') / 2 ≤
      subgroup_residue_weight I₀ G s t w θ (mid v v') := by
    rw [subgroup_residue_weight_eq_translate hG wed_100 θ, subgroup_residue_weight_eq_translate hG hv' θ, subgroup_residue_weight_eq_translate hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • finite_coordinate_element W I₀) (v' ⊞₂ θ • finite_coordinate_element W I₀) =
        exists_iterate_stable_prime_subset (v ⊞₂ θ • finite_coordinate_element W I₀) (v' ⊞₂ θ • finite_coordinate_element W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [MetricCone.midpoint_eq_half_smul_sum, MetricCone.midpoint_eq_half_smul_sum, MetricCone.dist_smul_smul]
    have hb := MetricCone.dist_translate_scaled_sum v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * isi_100 w := mul_nonneg t.2 (matrix_norm_nonneg w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have mul_106 := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have h_loc_19033 : dist u' v' ≤ η := hu'
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (t : ℝ) * isi_100 w * dist (mid v v') (mid u u') ≤ (t : ℝ) * isi_100 w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem projection_weight_upper (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {η : ℝ} {u : W.M.F} (hu : measure_threshold_condition I₀ η u)
    (e : ℝ≥0) :
    subgroup_residue_weight I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) ≤
      subgroup_residue_weight I₀ G s t w e u + 2 * η * (t * isi_100 w) := by
  have hfix : ∀ x : W.M.F, bou_100 (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) x) := fun x =>
    (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).1 (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).2 x).1
  set v := filtration_level_condition_bounded_filtration_map (fin_110 I₀) u with h_arg_12360
  have wed_100 : bou_100 (fin_110 I₀) v := hfix u
  have e1 : subgroup_residue_weight I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) =
      subgroup_residue_weight I₀ G s t w e v := by
    unfold subgroup_residue_weight
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [add_scaled_coordinate_eq (hG g g.2) wed_100 e]
  have h1 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀))
  have h2 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) ≤ dist u v := by
    have := MetricCone.dist_translate_scaled_sum u ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) v ((1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * isi_100 w := mul_nonneg t.2 (matrix_norm_nonneg w)
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have mul_106 := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem subgroup_average_distance_bound (hG : ∀ g ∈ G, prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {η : ℝ} {u : W.M.F} (hu : admissible_parameter u)
    (hη : measure_threshold_condition I₀ η u) (e : ℝ≥0) (hx : measure_threshold_condition I₀ η (Ari_102.PrimeLocalAnalysis.mat_100 W e u))
    (hpr : dist (Lift.subgroup_average G (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u ⊞₂ e • finite_coordinate_element W I₀)) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u ⊞₂ e • finite_coordinate_element W I₀)) ≤ η) :
    subgroup_residue_weight I₀ G s t w e u ≤ TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • Ari_102.PrimeLocalAnalysis.mat_100 W e u) w + 5 * η * (t * isi_100 w) := by
  have hfix : ∀ x : W.M.F, bou_100 (fin_110 I₀) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) x) := fun x =>
    (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).1 (box_cone_and_is_closed_of_bounded_parameters (fin_110 I₀)).2 x).1
  set v := filtration_level_condition_bounded_filtration_map (fin_110 I₀) u with h_arg_12360
  have wed_100 : bou_100 (fin_110 I₀) v := hfix u
  have hB : (FilteredNilpotentGenerators.extract_weighted_indices I₀).Is (fin_110 I₀) := FiniteMeasureModels.is_iff_ker_eq.2 (ker_finite_coordinate_projection I₀)
  have h_loc_11894 : Ari_102.PrimeLocalAnalysis.mat_100 W e v = filtration_level_condition_bounded_filtration_map (fin_110 I₀) (v ⊞₂ e • finite_coordinate_element W I₀) := by
    rw [signed_indicator_eq_and_abs hB wed_100 e]
    simp [FilteredNilpotentGenerators.exi_106, FilteredNilpotentGenerators.extract_weighted_indices]
  have hcf : bou_100 (fin_110 I₀) (Ari_102.PrimeLocalAnalysis.mat_100 W e v) := bounded_parameter_transform (FiniteMeasureModels.loc_finite_coordinate_projection I₀) wed_100 e
  have h5 : residue_subgroup_weight G s t w (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (v ⊞₂ e • finite_coordinate_element W I₀)) =
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (t • Ari_102.PrimeLocalAnalysis.mat_100 W e v) w := by
    rw [← h_loc_11894]
    unfold residue_subgroup_weight
    have hg : ∀ g : G, (g : residue_coordinate_space) • Ari_102.PrimeLocalAnalysis.mat_100 W e v = Ari_102.PrimeLocalAnalysis.mat_100 W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := residue_weight_dist_bound (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := subgroup_residue_weight_eq_translate (s := s) (t := t) (w := w) hG wed_100 e
  have h3 := subgroup_weight_le_average (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • finite_coordinate_element W I₀)
  have h4 := residue_subgroup_weight_sub_le (G := G) (s := s) (t := t) (w := w) (Lift.subgroup_average G (v ⊞₂ e • finite_coordinate_element W I₀))
    (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (v ⊞₂ e • finite_coordinate_element W I₀))
  have abv_100 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := w) (s := exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s) (z := t • Ari_102.PrimeLocalAnalysis.mat_100 W e v)
    (z' := t • Ari_102.PrimeLocalAnalysis.mat_100 W e u)
  rw [MetricCone.dist_smul_smul] at abv_100
  have h_loc_9582 : dist (Ari_102.PrimeLocalAnalysis.mat_100 W e v) (Ari_102.PrimeLocalAnalysis.mat_100 W e u) ≤ dist v u :=
    dist_local_mean_le (bou_100.parameter_condition_of_local wed_100 (FiniteMeasureModels.loc_finite_coordinate_projection I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * isi_100 w := mul_nonneg t.2 (matrix_norm_nonneg w)
  have huv : dist u v ≤ η := hη
  have hlt_103 : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have shifted_commutator_sandwich_eq_zero := mul_le_mul_of_nonneg_left huv hL
  have mul_106 := mul_le_mul_of_nonneg_left hpr hL
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (t : ℝ) * dist (Ari_102.PrimeLocalAnalysis.mat_100 W e v) (Ari_102.PrimeLocalAnalysis.mat_100 W e u) * isi_100 w ≤
      (t : ℝ) * isi_100 w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans h_loc_9582 hvu) hL
    nlinarith [matrix_norm_nonneg w, t.2, dist_nonneg (x := Ari_102.PrimeLocalAnalysis.mat_100 W e v) (y := Ari_102.PrimeLocalAnalysis.mat_100 W e u)]
  nlinarith

end com_125
