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

theorem inf_measure_eq_min_pushforward (x y : Mri_100 L) : (x ⊓ y).exists_computable_theta_level = (theta_add_two_smul x y).map fun p => min p.1 p.2 := by
  refine mee_100 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun p : ℝ × ℝ => min p.1 p.2) ⁻¹' Ici a = Ici a ×ˢ Ici a by
      ext; simp only [mem_preimage, mem_prod, mem_Ici, le_min_iff], measure_upper_rectangle_eq_inf]; rfl
theorem dimension_sub_inf (x y : Mri_100 L) (r : ℝ) :
    ∫ p, max (p.2 - p.1 - r) 0 ∂theta_add_two_smul x y = y.mul_volume_ball_le_lintegral_of_circle_average - (x.represents_ultralimit_scalar_action r ⊓ y).mul_volume_ball_le_lintegral_of_circle_average := by
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (theta_add_two_smul x y) :=
    (mem_lp_snd x y).integrable one_le_two
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, Mri_100.mul_volume_ball_le_lintegral_of_circle_average, inf_measure_eq_min_pushforward, theta_translate_left, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), ← coupling_snd_marginal x y,
    integral_map measurable_snd.aemeasurable (by fun_prop),
    ← integral_sub h2 (g := fun p : ℝ × ℝ => min (p.1 + r) p.2)
      ((((fst_mem_lp_two x y).integrable one_le_two).add (integrable_const r)).inf h2)]
  congr 1 with p; rw [min_def, max_def]; split_ifs <;> linarith
theorem filtration_degree_add_identity (h : compatible_ring_filtrations n n') (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)).mul_volume_ball_le_lintegral_of_circle_average = (x ⊓ y).mul_volume_ball_le_lintegral_of_circle_average + n.mul_volume_ball_le_lintegral_of_circle_average := by
  have e1 := projection_coloring_mono (le_inf (box_mono_2 inf_le_left le_rfl) (box_mono_2 inf_le_right le_rfl) :
    (x ⊓ y) ⊞₂ n ≤ (x ⊞₂ n) ⊓ (y ⊞₂ n))
  have e2 := projection_coloring_mono (le_inf
    (by simpa [h.double_translate_eq_self hx] using box_mono_2 (inf_le_left : _ ≤ x ⊞₂ n) (le_refl n'))
    (by simpa [h.double_translate_eq_self hy] using box_mono_2 (inf_le_right : _ ≤ y ⊞₂ n) (le_refl n')) :
    ((x ⊞₂ n) ⊓ (y ⊞₂ n)) ⊞₂ n' ≤ x ⊓ y)
  rw [filtration_sum_projection] at e1 e2; linarith [h.mul_volume_ball_le_lintegral_of_circle_average]
theorem weighted_matrix_condition_translate (hx : weighted_witt_matrix_condition n n' x) (r : ℝ) : weighted_witt_matrix_condition n n' (x.represents_ultralimit_scalar_action r) :=
  fun a => hx (a - r)
theorem theta_differences_translate_eq (h : compatible_ring_filtrations n n') (hx : weighted_witt_matrix_condition n n' x) (hy : weighted_witt_matrix_condition n n' y) :
    ((theta_add_two_smul (x ⊞₂ n) (y ⊞₂ n)).map fun q => q.1 - q.2) = (theta_add_two_smul x y).map fun q => q.1 - q.2 := by
  rw [joint_measure_swap (y ⊞₂ n), joint_measure_swap y, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map (by fun_prop) measurable_swap]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap]
  have int (u v : Mri_100 L) : Integrable id ((theta_add_two_smul u v).map fun q => q.2 - q.1) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2
      (((mem_lp_snd u v).integrable one_le_two).sub ((fst_mem_lp_two u v).integrable one_le_two))
  refine ContinuousAverages.measure_eq_of_call_integrals (int _ _) (int _ _) fun r => ?_
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    dimension_sub_inf, dimension_sub_inf, ← scalar_action_add_left, filtration_degree_add_identity h (weighted_matrix_condition_translate hy r) hx,
    filtration_sum_projection]; ring

end Ari_102.PrimeLocalAnalysis.SubmoduleEstimates
