module

public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
import P.FiltrationSumProjection_M65838
import P.TendstoCallDifferenceTailMeasure_M05623

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
open MetricCone Mri_100
variable {L : Type*} [CompleteValuedLattice L] {n n' x y : Mri_100 L}

theorem inf_measure_eq_min_pushforward (x y : Mri_100 L) : (x ⊓ y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => min p.1 p.2 :=
  mee_100 _ fun a => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_inf_eq_bot_of_positive_sum, ← measure_upper_rectangle_eq_inf]
    congr 1
    ext p
    simp [Prod.le_def]

theorem dimension_sub_inf (x y : Mri_100 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂theta_add_two_smul x y = y.mul_volume_ball_le_lintegral_of_circle_average - (x.represents_ultralimit_scalar_action r ⊓ y).mul_volume_ball_le_lintegral_of_circle_average := by
  have int : Integrable (fun p : ℝ × ℝ => min (p.1 + r) p.2) (theta_add_two_smul x y) :=
    ((integrable_fst_joint_measure x y).add (integrable_const r)).inf (integrable_snd_1 x y)
  rw [integral_snd_eq x y, mul_volume_ball_le_lintegral_of_circle_average, inf_measure_eq_min_pushforward, integral_map (by fun_prop) (by fun_prop), theta_translate_left,
    integral_map (by fun_prop) (by fun_prop), ← integral_sub (integrable_snd_1 x y) int]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem filtration_degree_add_identity (h : compatible_ring_filtrations n n') (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).mul_volume_ball_le_lintegral_of_circle_average = (x ⊓ y).mul_volume_ball_le_lintegral_of_circle_average + n.mul_volume_ball_le_lintegral_of_circle_average := by
  refine le_antisymm ?_ ?_
  · have le : (x ⊞₂ n) ⊓ (y ⊞₂ n) ⊞₂ n' ≤ x ⊓ y :=
      le_inf ((box_mono_2 inf_le_left le_rfl).trans_eq (h.double_translate_eq_self hx))
        ((box_mono_2 inf_le_right le_rfl).trans_eq (h.double_translate_eq_self hy))
    have := projection_coloring_mono le
    rw [filtration_sum_projection, h.mul_volume_ball_le_lintegral_of_circle_average] at this
    linarith
  · rw [← filtration_sum_projection]
    exact projection_coloring_mono (le_inf (box_mono_2 inf_le_left le_rfl) (box_mono_2 inf_le_right le_rfl))

theorem weighted_matrix_condition_translate (hx : weighted_witt_matrix_condition n n' x) (r : ℝ) : weighted_witt_matrix_condition n n' (x.represents_ultralimit_scalar_action r) := fun a => hx (a - r)

theorem theta_differences_translate_eq (h : compatible_ring_filtrations n n') (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) :
    ((theta_add_two_smul (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (theta_add_two_smul x y).map fun q => q.1 - q.2 := by
  have int : ∀ u v : Mri_100 L, Integrable (fun t => t) ((theta_add_two_smul u v).map fun q => q.1 - q.2) := fun u v =>
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_fst_joint_measure u v).sub (integrable_snd_1 u v))
  have cut : ∀ (u v : Mri_100 L) (r : ℝ), ∫ t, max (t - r) 0 ∂((theta_add_two_smul u v).map fun q => q.1 - q.2) =
      u.mul_volume_ball_le_lintegral_of_circle_average - (v.represents_ultralimit_scalar_action r ⊓ u).mul_volume_ball_le_lintegral_of_circle_average := fun u v r => by
    rw [← dimension_sub_inf, joint_measure_swap v u, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    rfl
  refine ContinuousAverages.measure_eq_of_call_integrals (int _ _) (int _ _) fun r => ?_
  rw [cut, cut, ← scalar_action_add_left, filtration_degree_add_identity h (weighted_matrix_condition_translate hy r) hx, filtration_sum_projection]
  ring

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
