module

public import P.ValMono_M81603
public import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102

namespace Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private theorem theta_pair_translate (x y : Mri_100 L) (c d : ℝ) :
    theta_add_two_smul (x.represents_ultralimit_scalar_action c) (y.represents_ultralimit_scalar_action d) = (theta_add_two_smul x y).map fun p => (p.1 + c, p.2 + d) := by
  apply joint_measure_eq_of_upper_rectangles; intro a b
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    shift_step, shift_step, ← measure_upper_rectangle_eq_inf]
  congr 1; ext p; simp [Prod.le_def]

theorem theta_translate_left (x y : Mri_100 L) (c : ℝ) :
    theta_add_two_smul (x.represents_ultralimit_scalar_action c) y = (theta_add_two_smul x y).map fun p => (p.1 + c, p.2) := by
  simpa only [scalar_action_zero, add_zero] using theta_pair_translate x y c 0

private theorem measurable_local_mean_transform (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem step_pair_eq_indicator_map (x y : Mri_100 L) (a : ℝ) :
    theta_add_two_smul (algebraic_independent_of_adjoin_eq_top (x.step a)) y = (theta_add_two_smul x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) := by
  apply joint_measure_eq_of_upper_rectangles; intro s b
  rw [map_measureReal_apply ((measurable_local_mean_transform a measurable_const measurable_const).prodMk
    measurable_snd) (measurableSet_Ici.prod measurableSet_Ici), single_step_apply]
  split_ifs with h0 h1
  on_goal 1 => rw [top_inf_eq, ← measure_univ_prod_ici x y b]; congr 1
  on_goal 2 => rw [← measure_upper_rectangle_eq_inf]; congr 1
  on_goal 3 => rw [bot_inf_eq, CompleteValuedLattice.val_bot]; refine (congrArg _ ?_).trans measureReal_empty
  all_goals ext p; simp only [mem_preimage, mem_prod, mem_Ici, mem_univ, mem_empty_iff_false]
  all_goals split_ifs <;> grind

theorem eq_integral_fst (x y : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.1 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_snd_eq (x y : Mri_100 L) : y.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.2 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← coupling_snd_marginal x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst_joint_measure (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable (by norm_num)
theorem integrable_snd_1 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.2) (theta_add_two_smul x y) :=
  (mem_lp_snd x y).integrable (by norm_num)
theorem integrable_coordinate_product (x y : Mri_100 L) :
    Integrable (fun p : ℝ × ℝ => p.1 * p.2) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable_mul (mem_lp_snd x y)

theorem pairing_translate_left (x y : Mri_100 L) (c : ℝ) : matrix_family_bilinear_form (x.represents_ultralimit_scalar_action c) y = matrix_family_bilinear_form x y + c * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [independent_sum_matrix_estimate, independent_sum_matrix_estimate, theta_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [add_mul, integral_add (integrable_coordinate_product x y) ((integrable_snd_1 x y).const_mul c),
    integral_const_mul, ← integral_snd_eq x]

theorem pairing_translate_right (x y : Mri_100 L) (c : ℝ) : matrix_family_bilinear_form x (y.represents_ultralimit_scalar_action c) = matrix_family_bilinear_form x y + c * x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [matrix_family_pairing_comm, pairing_translate_left, matrix_family_pairing_comm]

theorem scalar_action_preserves_constants (c : ℝ) : (0 : Mri_100 L).represents_ultralimit_scalar_action c = const c :=
  Mri_100.ext (funext fun a => by simp only [shift_step, zero_step, const_step, sub_nonpos])

theorem bilinear_form_const_left (c : ℝ) (y : Mri_100 L) : matrix_family_bilinear_form (const c) y = c * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← scalar_action_preserves_constants, pairing_translate_left, bilinear_form_zero_left, zero_add]

theorem first_moment_translate (x : Mri_100 L) (c : ℝ) : (x.represents_ultralimit_scalar_action c).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average + c * paired_integrals_eq_diagonal L := by
  rw [eq_integral_fst _ x, theta_translate_left, integral_map (by fun_prop) (by fun_prop)]
  simp [integral_add (integrable_fst_joint_measure x x) (integrable_const c), pair_measure_univ, ← eq_integral_fst, mul_comm]

theorem ae_mem_interval_of_step_bounds {x : Mri_100 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.exists_computable_theta_level, a ∈ Icc (-R) R := by
  have hlo : x.exists_computable_theta_level (Iio (-R)) = 0 := by
    rw [← measureReal_eq_zero_iff, measure_below_eq_total_sub_step, h₁]; simp [paired_integrals_eq_diagonal]
  have height_linear_forms_le : ∀ a > R, x.exists_computable_theta_level (Ici a) = 0 := fun a ha => by
    rw [← measureReal_eq_zero_iff, measure_ici_eq_step, h₂ a ha, CompleteValuedLattice.val_bot]
  have hhi : x.exists_computable_theta_level (Ioi R) = 0 := by
    refine measure_mono_null (fun a (h : R < a) => ?_)
      (measure_iUnion_null fun n : ℕ => height_linear_forms_le (R + 1 / (n + 1))
        (lt_add_of_pos_right R (by positivity)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) (measure_union_null hlo hhi))
  simpa only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_and_or, not_le] using ha

theorem residue_weight_eq_succ (t : ℝ≥0) (x : Mri_100 L) : (t • x).mul_volume_ball_le_lintegral_of_circle_average = t * x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [smul_eq_left_mul_matrix, eq_integral_fst _ (eval_weighted_homogeneous_scale 1 x), paired_measure_smul, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_const_mul, ← eq_integral_fst]

theorem transition_eq_integral_threshold (x y : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂theta_add_two_smul x y := by
  rw [independent_sum_matrix_estimate, step_pair_eq_indicator_map, integral_map
    ((measurable_local_mean_transform a measurable_const measurable_const).prodMk measurable_snd).aemeasurable
    (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem residual_filtration_step_one (S : L) : (algebraic_independent_of_adjoin_eq_top S).step 1 = S :=
  step_indicator S one_pos le_rfl

theorem residual_pairing_eq_val_inf (x y : Mri_100 L) (a b : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) (algebraic_independent_of_adjoin_eq_top (y.step b)) = val (x.step a ⊓ y.step b) := by
  rw [transition_eq_integral_threshold, joint_measure_swap (algebraic_independent_of_adjoin_eq_top (y.step b)) x, step_pair_eq_indicator_map,
    integral_map measurable_swap.aemeasurable
      (by exact (measurable_local_mean_transform a measurable_snd measurable_const).aestronglyMeasurable),
    integral_map ((measurable_local_mean_transform b measurable_const measurable_const).prodMk
      measurable_snd).aemeasurable (by exact ((measurable_local_mean_transform a measurable_snd
        measurable_const).comp measurable_swap).aestronglyMeasurable), inf_comm, ← measure_upper_rectangle_eq_inf,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1; ext p; by_cases a ≤ p.2 <;> by_cases b ≤ p.1 <;> simp [indicator, Prod.le_def, *]

theorem bilinear_residual_eq_val_inf (S T : L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) = val (S ⊓ T) := by
  simpa only [residual_filtration_step_one] using residual_pairing_eq_val_inf (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) 1 1

theorem residual_top : algebraic_independent_of_adjoin_eq_top (⊤ : L) = const 1 :=
  Mri_100.ext (funext fun a => by
    rw [single_step_apply, const_step]; split_ifs <;> first | rfl | (exfalso; linarith))

theorem residual_bot : algebraic_independent_of_adjoin_eq_top (⊥ : L) = 0 :=
  Mri_100.ext (funext fun a => by rw [single_step_apply, zero_step]; split_ifs <;> rfl)

theorem residual_total_eq_val (S : L) : (algebraic_independent_of_adjoin_eq_top S).mul_volume_ball_le_lintegral_of_circle_average = val S := by
  rw [← one_mul (algebraic_independent_of_adjoin_eq_top S).mul_volume_ball_le_lintegral_of_circle_average, ← bilinear_form_const_left, ← residual_top, bilinear_residual_eq_val_inf, top_inf_eq]

theorem projection_eq_zero_of_galois : (0 : Mri_100 L).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [← residual_bot, residual_total_eq_val, CompleteValuedLattice.val_bot]

theorem average_const_1 (c : ℝ) : (const c : Mri_100 L).mul_volume_ball_le_lintegral_of_circle_average = c * paired_integrals_eq_diagonal L := by
  rw [← scalar_action_preserves_constants, first_moment_translate, projection_eq_zero_of_galois, zero_add]

theorem sq_eq_val (S : L) : isi_100 (algebraic_independent_of_adjoin_eq_top S) ^ 2 = val S := by
  rw [← pairing_self_eq_norm_sq, bilinear_residual_eq_val_inf, inf_idem]

theorem norm_sq_eq_integral_sq (x : Mri_100 L) : isi_100 x ^ 2 = ∫ a, a ^ 2 ∂x.exists_computable_theta_level := by
  rw [← pairing_self_eq_norm_sq, independent_sum_matrix_estimate, joint_measure_self_eq_diagonal, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem filtration_map_level {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (x : Mri_100 L) :
    (ultraproduct_order_hom_transfer f wed_100 ht x).exists_computable_theta_level = x.exists_computable_theta_level :=
  mee_100 _ fun a => by rw [measure_ici_eq_step, map_filtration_step, wed_100]

theorem map_filtration_value {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (x : Mri_100 L) :
    (ultraproduct_order_hom_transfer f wed_100 ht x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by
  simp only [mul_volume_ball_le_lintegral_of_circle_average, filtration_map_level]

theorem dist_ultraproduct_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht)
    (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : Mri_100 L) : dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = dist x y := by
  have hl : theta_add_two_smul (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = theta_add_two_smul x y :=
    joint_measure_eq_of_upper_rectangles _ _ fun a b => by rw [measure_upper_rectangle_eq_inf, map_filtration_step, map_filtration_step, ← hi, wed_100]
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, hl]

theorem dist_scalar_action_1 (x y : Mri_100 L) (c : ℝ) : dist (x.represents_ultralimit_scalar_action c) (y.represents_ultralimit_scalar_action c) = dist x y := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, frame_dist_sq_eq_integral, frame_dist_sq_eq_integral, theta_pair_translate,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext p; ring

theorem filtration_square_le {x : Mri_100 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    isi_100 x ^ 2 ≤ R ^ 2 * paired_integrals_eq_diagonal L := by
  rw [norm_sq_eq_integral_sq]
  calc ∫ a, a ^ 2 ∂x.exists_computable_theta_level ≤ ∫ _, R ^ 2 ∂x.exists_computable_theta_level :=
        integral_mono_ae (mem_lp_two_id x).integrable_sq (integrable_const _)
          ((ae_mem_interval_of_step_bounds h₁ h₂).mono fun a ha => sq_le_sq' ha.1 ha.2)
    _ = R ^ 2 * paired_integrals_eq_diagonal L := by rw [integral_const, measure_real_univ, smul_eq_mul, mul_comm]

private theorem int_107 (x y : Mri_100 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (theta_add_two_smul x y)) := by
  refine Integrable.mono' (((integrable_snd_1 x y).norm).comp_snd _) ?_ ?_
  · exact (Measurable.ite (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) measurable_const).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    split_ifs <;> simp

theorem interval_integrable_step_pairing (x y : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step c)) y) volume a b := by
  rw [intervalIntegrable_iff]
  simp_rw [transition_eq_integral_threshold]
  exact (int_107 x y (a ⊓ b) (a ⊔ b)).integral_prod_left

theorem pairing_eq_integral_add_boundary {x : Mri_100 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤)
    (h₂ : ∀ a > R, x.step a = ⊥)
    (y : Mri_100 L) : matrix_family_bilinear_form x y = -R * y.mul_volume_ball_le_lintegral_of_circle_average + ∫ a in -R..R, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y := by
  have hae : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_joint_measure]; exact ae_mem_interval_of_step_bounds h₁ h₂)
  have combine_arithmetic_bounds : ∀ p : ℝ × ℝ, p.1 ∈ Icc (-R) R →
      ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    intro p hp
    have : (fun a : ℝ => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      funext a; simp [indicator, mem_Iic]
    rw [this, integral_indicator_const _ measurableSet_Iic,
      measureReal_restrict_apply measurableSet_Iic,
      Iic_inter_Ioc_of_le hp.2, Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_of_le (by linarith)]
  simp_rw [transition_eq_integral_threshold]
  rw [integral_integral_swap (f := fun a (p : ℝ × ℝ) => if a ≤ p.1 then p.2 else 0)
    (int_107 x y (-R) R), integral_congr_ae (hae.mono fun p hp => combine_arithmetic_bounds p hp),
    integral_add (integrable_coordinate_product x y) ((integrable_snd_1 x y).const_mul R),
    integral_const_mul, ← integral_snd_eq, independent_sum_matrix_estimate]
  ring

end Mri_100

end Ari_102
