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
  ((memLp_id_gaussianReal 1).integrable (by norm_num)).const_mul d

private theorem integral_gaussian_neg_part (d ϑ : ℝ) : ∫ z, max (-(d * z) - ϑ) 0 ∂gaussianReal 0 1 = scale_threshold_1 d ϑ := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := (-·)) (f := fun z => max (d * z - ϑ) 0)
    (by fun_prop) (by fun_prop)
  simp_all [scale_threshold_1, gaussianReal_map_neg]

theorem integral_scale_threshold_1 (d : ℝ) :
    2 * ∫ ϑ in Ioi (0 : ℝ), (scale_threshold_1 d ϑ + scale_threshold_1 d ϑ) = d ^ 2 := by
  have cut := ContinuousAverages.int_107 (int_101 d)
  have one : IntegrableOn (scale_threshold_1 d) (Ioi 0) := integrable_on_of_le_threshold
    (fun a b hab => integral_mono (cut b) (cut a) fun z => by dsimp; gcongr)
    (scale_threshold_nonneg d) fun _ => le_rfl
  have key := ContinuousAverages.integral_sq_tail_formula (μ := gaussianReal 0 1) (X := (d * ·)) (by fun_prop)
    (int_101 d) (by simp only [integral_gaussian_neg_part]; exact one.add one)
  have dot_product_singleton_words : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_id_gaussianReal] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 1) aemeasurable_id integral_id_gaussianReal).symm
  simp only [integral_gaussian_neg_part, mul_pow, integral_const_mul, dot_product_singleton_words, mul_one] at key
  exact key.2.symm

variable {L : Type*} [CompleteValuedLattice L]

theorem pairing_eq_integral_pos_part (y : Mri_100 L) (ϑ : ℝ) :
    ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Mri_100.theta_add_two_smul y 0 = ∫ a, max (a - ϑ) 0 ∂y.exists_computable_theta_level := by
  have e : Mri_100.theta_add_two_smul y 0 = y.exists_computable_theta_level.map fun a => (a, 0) := Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), Mri_100.zero_step]
    split_ifs with hb <;> simp [hb, ← Mri_100.measure_ici_eq_step, CompleteValuedLattice.val_bot, preimage, Ici_def]
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp

theorem filtration_measure_eq_gaussian {y : Mri_100 L} {d : ℝ} (h : ∀ ϑ, ∫ a, max (a - ϑ) 0 ∂y.exists_computable_theta_level = scale_threshold_1 d ϑ) :
    y.exists_computable_theta_level = (gaussianReal 0 1).map fun z => d * z := by
  have int : Integrable (fun a => a) y.exists_computable_theta_level := Mri_100.map_fst_joint_measure y y ▸
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (Mri_100.integrable_fst_joint_measure y y)
  refine ContinuousAverages.measure_eq_of_call_integrals int
    ((integrable_map_measure (by fun_prop) (by fun_prop)).2 (int_101 d)) fun r => ?_
  rw [h, integral_map (by fun_prop) (by fun_prop), scale_threshold_1]

theorem gaussian_scale_tail (d b : ℝ) : ((gaussianReal 0 1).map fun z => d * z).real (Ici b) = matrix_scale_bound d b :=
  map_measureReal_apply (by fun_prop) measurableSet_Ici

theorem scaled_gaussian_singleton {d : ℝ} (hd : d ≠ 0) (b : ℝ) : ((gaussianReal 0 1).map fun z => d * z) {b} = 0 := by
  rw [gaussianReal_map_const_mul]
  exact gaussianReal_absolutelyContinuous _ (by simp [← NNReal.coe_ne_zero, hd]) Real.volume_singleton

theorem eq_smul_of_norm_dist {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {x y : X} {ξ : ℝ≥0}
    (hn : isi_100 y = ξ * isi_100 x) (hd : dist y x = |(ξ : ℝ) - 1| * isi_100 x) : y = ξ • x := by
  have h := matrix_family_bilinear_form_smul_right ξ y x
  simp only [matrix_family_bilinear_form, gauss_valuation_smul, hn, hd, mul_pow, sq_abs] at h
  exact dist_eq_zero.1 (sq_eq_zero_iff.1 (by linear_combination -2 * h))

end Ari_102.is_admissible_residue_matrix
