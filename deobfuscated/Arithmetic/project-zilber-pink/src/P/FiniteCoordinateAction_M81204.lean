module
public import P.RealWeightKernel_M71284
public import P.FiniteProjectionPairing_M33838

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense] (I₀ : Finset prime_measure_index)

def measure_threshold_condition (η : ℝ) (u : W.M.F) : Prop := dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) ≤ η

variable {I₀}

theorem threshold_zero {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) : measure_threshold_condition I₀ 0 u := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)
  unfold measure_threshold_condition filtration_level_condition_bounded_filtration_map
  rw [pro_108 (hc.1.clo_100 hc.2) hu, dist_self]

theorem measure_threshold_condition.box {η η' : ℝ} {u u' : W.M.F} (hu : measure_threshold_condition I₀ η u) (hu' : measure_threshold_condition I₀ η' u') :
    measure_threshold_condition I₀ (η + η') (u ⊞₂ u') := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)
  have hC := hc.1.clo_100 hc.2
  unfold measure_threshold_condition at *
  calc dist (u ⊞₂ u') (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u ⊞₂ filtration_level_condition_bounded_filtration_map (fin_110 I₀) u') :=
        dist_proj_le hC _ (hc.1.box _ (proj_mem hC u) _ (proj_mem hC u'))
    _ ≤ dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) + dist u' (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u') := MetricCone.dist_translate_scaled_sum _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem measure_threshold_condition.smul {η : ℝ} {u : W.M.F} (hu : measure_threshold_condition I₀ η u) (c : ℝ≥0) : measure_threshold_condition I₀ (c * η) (c • u) := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) (fin_110 I₀)
  have hC := hc.1.clo_100 hc.2
  unfold measure_threshold_condition at *
  calc dist (c • u) (filtration_level_condition_bounded_filtration_map (fin_110 I₀) (c • u)) ≤ dist (c • u) (c • filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) :=
        dist_proj_le hC _ (hc.1.smul c _ (proj_mem hC u))
    _ = c * dist u (filtration_level_condition_bounded_filtration_map (fin_110 I₀) u) := MetricCone.dist_smul_smul c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem measure_threshold_condition.mono {η η' : ℝ} {u : W.M.F} (hu : measure_threshold_condition I₀ η u) (h : η ≤ η') : measure_threshold_condition I₀ η' u :=
  le_trans hu h

variable {g : residue_coordinate_space}

theorem coordinate_projection_action_pairing (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition W (fin_110 I₀)) (g • finite_coordinate_element W I₀) := by
  have h := finite_coordinate_compatible_pair (W := W) I₀
  have e : g • witt_lift_matrix_condition W (fin_110 I₀) = witt_lift_matrix_condition W (fin_110 I₀) := by rw [smul_local_observable g (FiniteMeasureModels.loc_finite_coordinate_projection I₀), hg]
  unfold Mri_100.compatible_ring_filtrations at *
  rw [← e, ← smul_box_add, h, pri_109]

theorem finite_coordinate_action (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) :
    HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I₀)) (g • finite_coordinate_element W I₀) u := by
  have hl : supported_on_variables I₀ u := hu.supported_on_of_depends_on (FiniteMeasureModels.finite_coordinate_projection_depends_on I₀)
  have hp : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I₀)) (finite_coordinate_element W I₀) u := finite_projection_pairing hl
  have hu' : g • u = u := hu g hg
  have h2 : matrix_family_bilinear_form u (finite_coordinate_element W I₀) = matrix_family_bilinear_form (g • u) (g • finite_coordinate_element W I₀) := (bilinear_form_smul_invariant_1 g _ _).symm
  rw [hu'] at h2
  unfold MetricCone.HomogeneousEliminationData at hp ⊢
  rw [← h2]
  exact hp

theorem fixed_add_smul_equivariant (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • finite_coordinate_element W I₀) = g • (u ⊞₂ θ • finite_coordinate_element W I₀) := by
  rw [smul_box_add, hu g hg, smul_comm g θ (finite_coordinate_element W I₀)]

theorem add_scaled_coordinate_eq (hg : prime_power_lift_condition_reindex g (fin_110 I₀) = fin_110 I₀) {u : W.M.F} (hu : bou_100 (fin_110 I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) ⊞₂ (1 / 2 + e) • (g • finite_coordinate_element W I₀) = u ⊞₂ e • (g • finite_coordinate_element W I₀) := by
  have h : witt_lift_matrix_condition W (fin_110 I₀) ⊞₂ g • finite_coordinate_element W I₀ = 0 := coordinate_projection_action_pairing hg
  have hpu := finite_coordinate_action hg hu
  have hF : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I₀)) (g • finite_coordinate_element W I₀) (witt_lift_matrix_condition W (fin_110 I₀)) := finite_coordinate_action hg (bounded_parameter_set_of_loc (FiniteMeasureModels.loc_finite_coordinate_projection I₀))
  have hx : MetricCone.HomogeneousEliminationData (witt_lift_matrix_condition W (fin_110 I₀)) (g • finite_coordinate_element W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • witt_lift_matrix_condition W (fin_110 I₀)) :=
    HomogeneousEliminationData.box h hpu (hF.smul _)
  have h1 := (HomogeneousEliminationData.opposite_translations_cancel h hpu 0 (1 / 2)).2
  rw [zero_add, MetricCone.nnreal_zero_smul, MetricCone.box_zero_eq_top] at h1
  have h' : g • finite_coordinate_element W I₀ ⊞₂ witt_lift_matrix_condition W (fin_110 I₀) = 0 := by rw [MetricCone.binary_sum_comm]; exact h
  have h2 := (HomogeneousEliminationData.opposite_translations_cancel h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end com_125
