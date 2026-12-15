module

public import P.WeightedNormMulLe_M78772
public import P.PlaneMeasureExponentialIntegrable_M78890

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegrableFunctions_3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : FinitelyGeneratedRelAlgClosedBase E E}
  (h : MatrixNormConvexity r) {ρ : MonotoneSubspacePair r} (W : NumberFieldApproximationData ρ)
include h

theorem scaled_filtration_step (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (hom_congruence_of_trace_nondegenerate h W (y • e)).step b = (hom_congruence_of_trace_nondegenerate h W e).step (b / y) := by
  rw [step_eq_read, step_eq_read, ← fiber_sum_scaling _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem joint_law_smul (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W (s • ξ)) (hom_congruence_of_trace_nondegenerate h W (t • η)) =
      (Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η)).map fun p => (s * p.1, t * p.2) := by
  refine Mri_100.joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    scaled_filtration_step h W ξ hs, scaled_filtration_step h W η ht, ← Mri_100.measure_upper_rectangle_eq_inf]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem law_smul (e : E) {y : ℝ} (hy : 0 < y) :
    (hom_congruence_of_trace_nondegenerate h W (y • e)).exists_computable_theta_level = (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level.map (y * ·) := by
  refine Mri_100.mee_100 _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, scaled_filtration_step h W e hy,
    ← Mri_100.measure_ici_eq_step]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem law_neg (e : E) : (hom_congruence_of_trace_nondegenerate h W (-e)).exists_computable_theta_level = (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level.map fun x => -x := by
  have low : ∀ b, (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level.real (Iio b) = 1 - chart_comparison_of_graded_generators ρ e b := fun b => by
    rw [Mri_100.measure_below_eq_total_sub_step, submodule_diagonal_mass_one h, step_eq_read, read_weighted_sum_zero]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply measure_eq_of_tail_comparison <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, tail_measure_eq_chart_comparison]
  · calc chart_comparison_of_graded_generators ρ (-e) c' ≤ 1 - chart_comparison_of_graded_generators ρ e (-c) := by
          have := chart_comparison_add_neg_le_one h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ chart_comparison_of_graded_generators ρ (-e) c := by
          have := chart_comparison_add_opposite h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem lintegral_exponential_eq_gaussian_moment (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := lintegral_exp_eq h W (t • e)
    rwa [law_smul h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [law_neg, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem integrable_gaussian_exp (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [lintegral_exponential_eq_gaussian_moment])

theorem integral_exponential_eq_gaussian_moment (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), lintegral_exponential_eq_gaussian_moment, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem measure_eq_scaled_gaussian (e : E) : (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := integral_transform_comparison (μ := (hom_congruence_of_trace_nondegenerate h W e).exists_computable_theta_level) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (integrable_gaussian_exp h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, integral_exponential_eq_gaussian_moment, integral_exp_standard_gaussian])
  rwa [Measure.map_id] at this

theorem mean_eq_zero (e : E) : (hom_congruence_of_trace_nondegenerate h W e).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  rw [Mri_100.mul_volume_ball_le_lintegral_of_circle_average, measure_eq_scaled_gaussian, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem pairing_eq_read_inf (ξ η : E) (a b : ℝ) : (hom_congruence_of_trace_nondegenerate h W ξ).step a ⊓ (hom_congruence_of_trace_nondegenerate h W η).step b =
    W.read Unit (ρ.weighted_sum_on_count_fibre ξ a ⟨0, 0⟩ ⊓ ρ.weighted_sum_on_count_fibre η b ⟨0, 0⟩) := by
  rw [step_eq_read, step_eq_read, read_inf W (kernel_le_weighted_sum _ _ _ _) (weighted_sum_zero_le_sup _ _ _ _)
    (kernel_le_weighted_sum _ _ _ _) (weighted_sum_zero_le_sup _ _ _ _)]

theorem law_add (ξ η : E) :
    (hom_congruence_of_trace_nondegenerate h W (ξ + η)).exists_computable_theta_level = (Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η)).map fun p => p.1 + p.2 :=
  Mri_100.theta_level_eq_map_add (fun a b => by
      rw [pairing_eq_read_inf, step_eq_read]
      exact (W.read Unit).monotone (h.inf_weighted_fibre_le_add ρ ξ η 0 a b))
    (by simp [mean_eq_zero])

theorem joint_mgf_eq (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    measure_transform (Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := integral_exponential_eq_gaussian_moment h W (s • ξ + t • η) 1
  rw [law_add, joint_law_smul h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [measure_transform] using this

theorem joint_exp_integrable (ξ η : E) : plane_measure_condition (Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η)) := by
  refine joint_exp_integrable_of_marginals (fun s => ?_) (fun t => ?_)
  · have := integrable_gaussian_exp h W ξ s
    rwa [← Mri_100.map_fst_joint_measure _ (hom_congruence_of_trace_nondegenerate h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := integrable_gaussian_exp h W η t
    rwa [← Mri_100.coupling_snd_marginal (hom_congruence_of_trace_nondegenerate h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem joint_measure_eq_plane_measure (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : Mri_100.theta_add_two_smul (hom_congruence_of_trace_nondegenerate h W ξ) (hom_congruence_of_trace_nondegenerate h W η) = plane_measure p q s := by
  refine eq_of_measure_transform_eq (joint_exp_integrable h W ξ η) (plane_measure_exponential_integrable p q s) fun a ha b hb => ?_
  rw [joint_mgf_eq h W ξ η ha hb, plane_measure_transform, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end Ari_102.FiniteConfigurations.IntegrableFunctions_3
