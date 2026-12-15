module

public import P.DifferentiableAtJacobianDet_M89238
import P.TendstoCallDifferenceTailMeasure_M05623
import P.ScaleThresholdNonneg_M52437

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102.is_admissible_residue_matrix
open MetricCone

private theorem int_101 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integral_gaussian_neg_part (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = scale_threshold_1 d ϑ := by
  have sym : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [scale_threshold_1, ← sym, integral_map (by fun_prop) (by fun_prop), sym]
  simp only [mul_neg, neg_neg]

theorem integral_scale_threshold_1 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (scale_threshold_1 d ϑ + scale_threshold_1 d ϑ) = d ^ 2 := by
  have anti : Antitone (scale_threshold_1 d) := fun ϑ h_loc_19482 h =>
    integral_mono (ContinuousAverages.int_107 (int_101 d) _) (ContinuousAverages.int_107 (int_101 d) _)
      fun z => max_le_max_right 0 (sub_le_sub_left h _)
  have int := integrable_on_of_le_threshold anti (scale_threshold_nonneg d) fun _ => le_rfl
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have sq := (ContinuousAverages.integral_sq_tail_formula (by fun_prop) (int_101 d)
    (by simp only [integral_gaussian_neg_part]; exact int.add int)).2
  simp only [integral_gaussian_neg_part, mul_pow, integral_const_mul, second, mul_one] at sq
  exact sq.symm

variable {L : Type*} [CompleteValuedLattice L]

theorem pairing_eq_integral_pos_part (y : Mri_100 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Mri_100.theta_add_two_smul y 0 = ∫ a, max (a - ϑ) 0 ∂y.exists_computable_theta_level := by
  have e := Mri_100.paired_measure_smul 1 0 y y
  rw [Mri_100.weighted_scale_one, Mri_100.weighted_scale_zero, ← Mri_100.zero_eq_mk_zero] at e
  rw [e, Mri_100.exists_computable_theta_level, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp

theorem filtration_measure_eq_gaussian {y : Mri_100 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.exists_computable_theta_level = scale_threshold_1 d ϑ) :
    y.exists_computable_theta_level = (gaussianReal 0 1).map fun z => d * z := by
  refine ContinuousAverages.measure_eq_of_call_integrals ((Mri_100.mem_lp_two_id y).integrable one_le_two)
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (int_101 d)) fun ϑ => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), scale_threshold_1]

theorem gaussian_scale_tail (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = matrix_scale_bound d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem scaled_gaussian_singleton {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton b)]
  exact Set.Subsingleton.measure_zero (Set.subsingleton_singleton.preimage (mul_right_injective₀ hd)) _

theorem eq_smul_of_norm_dist {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {x y : X} {ξ : ℝ≥0}
    (hn : isi_100 y = ξ * isi_100 x) (hd : dist y x = |(ξ : ℝ) - 1| * isi_100 x) : y = ξ • x := by
  have prod := dist_sq_eq_symm_integral y x
  have sq := dist_sq_eq_symm_integral y (ξ • x)
  rw [hd, mul_pow, sq_abs, hn] at prod
  rw [matrix_family_bilinear_form_smul_right, gauss_valuation_smul, hn] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination sq - ξ * prod))

end Ari_102.is_admissible_residue_matrix
