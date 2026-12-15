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

theorem theta_translate_left (x y : Mri_100 L) (c : ℝ) :
    theta_add_two_smul (x.represents_ultralimit_scalar_action c) y = (theta_add_two_smul x y).map fun p => (p.1 + c, p.2) :=
  joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), shift_step, ← measure_upper_rectangle_eq_inf]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_local_mean_transform (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem step_pair_eq_indicator_map (x y : Mri_100 L) (a : ℝ) :
    theta_add_two_smul (algebraic_independent_of_adjoin_eq_top (x.step a)) y = (theta_add_two_smul x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  joint_measure_eq_of_upper_rectangles _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_local_mean_transform a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [step_eq_top_of_nonpos _ h₀, top_inf_eq, ← measure_univ_prod_ici x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [step_indicator _ h₀ h₁, ← measure_upper_rectangle_eq_inf]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [step_eq_bot_of_one_lt _ h₁, bot_inf_eq, CompleteValuedLattice.val_bot, ← measureReal_empty (μ := theta_add_two_smul x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem eq_integral_fst (x y : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.1 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← map_fst_joint_measure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_snd_eq (x y : Mri_100 L) : y.mul_volume_ball_le_lintegral_of_circle_average = ∫ p, p.2 ∂theta_add_two_smul x y := by
  rw [mul_volume_ball_le_lintegral_of_circle_average, ← coupling_snd_marginal x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst_joint_measure (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable one_le_two
theorem integrable_snd_1 (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.2) (theta_add_two_smul x y) :=
  (mem_lp_snd x y).integrable one_le_two
theorem integrable_coordinate_product (x y : Mri_100 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).integrable_mul (mem_lp_snd x y)

theorem pairing_translate_left (x y : Mri_100 L) (c : ℝ) : matrix_family_bilinear_form (x.represents_ultralimit_scalar_action c) y = matrix_family_bilinear_form x y + c * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [independent_sum_matrix_estimate, independent_sum_matrix_estimate, theta_translate_left, integral_map (by fun_prop) (by fun_prop), integral_snd_eq x y, ← integral_const_mul,
    ← integral_add (integrable_coordinate_product x y) ((integrable_snd_1 x y).const_mul c)]
  simp only [add_mul]

theorem pairing_translate_right (x y : Mri_100 L) (c : ℝ) : matrix_family_bilinear_form x (y.represents_ultralimit_scalar_action c) = matrix_family_bilinear_form x y + c * x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [matrix_family_pairing_comm, pairing_translate_left, matrix_family_pairing_comm]

theorem scalar_action_preserves_constants (c : ℝ) : (0 : Mri_100 L).represents_ultralimit_scalar_action c = const c := by
  ext a; simp [zero_step, const_step]

theorem bilinear_form_const_left (c : ℝ) (y : Mri_100 L) : matrix_family_bilinear_form (const c) y = c * y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← scalar_action_preserves_constants, pairing_translate_left, bilinear_form_zero_left, zero_add]

theorem first_moment_translate (x : Mri_100 L) (c : ℝ) : (x.represents_ultralimit_scalar_action c).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average + c * paired_integrals_eq_diagonal L := by
  rw [eq_integral_fst _ x, theta_translate_left, integral_map (by fun_prop) (by fun_prop), eq_integral_fst x x,
    integral_add (integrable_fst_joint_measure x x) (integrable_const c), integral_const, pair_measure_univ, smul_eq_mul, mul_comm]

theorem projection_eq_zero_of_galois : (0 : Mri_100 L).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  simpa [bilinear_form_zero_right] using (bilinear_form_const_left (L := L) 1 0).symm

theorem average_const_1 (c : ℝ) : (const c : Mri_100 L).mul_volume_ball_le_lintegral_of_circle_average = c * paired_integrals_eq_diagonal L := by
  rw [← scalar_action_preserves_constants, first_moment_translate, projection_eq_zero_of_galois, zero_add]

theorem residue_weight_eq_succ (t : ℝ≥0) (x : Mri_100 L) : (t • x).mul_volume_ball_le_lintegral_of_circle_average = t * x.mul_volume_ball_le_lintegral_of_circle_average := by
  simpa [bilinear_form_const_left] using matrix_family_bilinear_form_smul_right t (const 1) x

theorem transition_eq_integral_threshold (x y : Mri_100 L) (a : ℝ) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂theta_add_two_smul x y := by
  rw [independent_sum_matrix_estimate, step_pair_eq_indicator_map, integral_map
    ((measurable_local_mean_transform a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem residual_filtration_step_one (S : L) : (algebraic_independent_of_adjoin_eq_top S).step 1 = S := step_indicator S one_pos le_rfl

theorem residual_pairing_eq_val_inf (x y : Mri_100 L) (a b : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) (algebraic_independent_of_adjoin_eq_top (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_local_mean_transform a measurable_const measurable_const)
  have law : theta_add_two_smul y (algebraic_independent_of_adjoin_eq_top (x.step a)) = (theta_add_two_smul x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [joint_measure_swap, step_pair_eq_indicator_map, Measure.map_map measurable_swap
      ((measurable_local_mean_transform a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [matrix_family_pairing_comm, transition_eq_integral_threshold, law, integral_map hm.aemeasurable
    (measurable_local_mean_transform b measurable_snd measurable_const).aestronglyMeasurable, ← measure_upper_rectangle_eq_inf,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem bilinear_residual_eq_val_inf (S T : L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) = val (S ⊓ T) := by
  simpa only [residual_filtration_step_one] using residual_pairing_eq_val_inf (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) 1 1

theorem residual_top : algebraic_independent_of_adjoin_eq_top (⊤ : L) = const 1 := by
  ext a; simp only [single_step_apply, const_step]; split_ifs with h h' <;> first | rfl | linarith

theorem residual_bot : algebraic_independent_of_adjoin_eq_top (⊥ : L) = 0 := by
  ext a; simp only [single_step_apply, zero_step, ite_self]

theorem residual_total_eq_val (S : L) : (algebraic_independent_of_adjoin_eq_top S).mul_volume_ball_le_lintegral_of_circle_average = val S := by
  simpa [residual_top, bilinear_form_const_left] using bilinear_residual_eq_val_inf ⊤ S

theorem sq_eq_val (S : L) : isi_100 (algebraic_independent_of_adjoin_eq_top S) ^ 2 = val S := by rw [← pairing_self_eq_norm_sq, bilinear_residual_eq_val_inf, inf_idem]

theorem norm_sq_eq_integral_sq (x : Mri_100 L) : isi_100 x ^ 2 = ∫ a, a ^ 2 ∂x.exists_computable_theta_level := by
  have diag : theta_add_two_smul x x = x.exists_computable_theta_level.map fun a => (a, a) := joint_measure_eq_of_upper_rectangles _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← measure_ici_eq_step]
    congr 1
    ext p
    simp
  rw [← pairing_self_eq_norm_sq, independent_sum_matrix_estimate, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem filtration_map_level {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (x : Mri_100 L) : (ultraproduct_order_hom_transfer f wed_100 ht x).exists_computable_theta_level = x.exists_computable_theta_level :=
  mee_100 _ fun a => by rw [measure_ici_eq_step, map_filtration_step, wed_100]

theorem map_filtration_value {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (x : Mri_100 L) :
    (ultraproduct_order_hom_transfer f wed_100 ht x).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average := by rw [mul_volume_ball_le_lintegral_of_circle_average, filtration_map_level, mul_volume_ball_le_lintegral_of_circle_average]

theorem dist_ultraproduct_transfer {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (wed_100) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : Mri_100 L) : dist (ultraproduct_order_hom_transfer f wed_100 ht x) (ultraproduct_order_hom_transfer f wed_100 ht y) = dist x y := by
  simp only [dist_eq_sqrt_integral, exists_monic_annihilator_of_commute, Con_101.rel, map_filtration_step, ← hi, wed_100]

theorem dist_scalar_action_1 (x y : Mri_100 L) (c : ℝ) : dist (x.represents_ultralimit_scalar_action c) (y.represents_ultralimit_scalar_action c) = dist x y := by
  have shift : ∀ (x y : Mri_100 L) r, exists_monic_annihilator_of_commute (x.represents_ultralimit_scalar_action c) (y.represents_ultralimit_scalar_action c) r = exists_monic_annihilator_of_commute x y r := fun x y r => by
    rw [exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, ← integral_sub_right_eq_self (fun a => Con_101.rel (x.step a) (y.step (a - r))) c]
    simp only [shift_step, sub_right_comm]
  simp only [dist_eq_sqrt_integral, shift]

theorem ae_mem_interval_of_step_bounds {x : Mri_100 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.exists_computable_theta_level, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.exists_computable_theta_level, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measure_below_eq_total_sub_step, h₁, paired_integrals_eq_diagonal, sub_self]
  have high : ∀ᵐ a ∂x.exists_computable_theta_level, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.exists_computable_theta_level (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [measure_ici_eq_step, h₂ _ hq, CompleteValuedLattice.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem filtration_square_le {x : Mri_100 L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    isi_100 x ^ 2 ≤ R ^ 2 * paired_integrals_eq_diagonal L := by
  rw [norm_sq_eq_integral_sq, ← measure_real_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (mem_lp_two_id x).integrable_sq (integrable_const _) ?_
  filter_upwards [ae_mem_interval_of_step_bounds h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem int_107 (x y : Mri_100 L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (theta_add_two_smul x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (theta_add_two_smul x y)) :=
    (integrable_snd_1 x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem interval_integrable_step_pairing (x y : Mri_100 L) (a b : ℝ) :
    IntervalIntegrable (fun c => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step c)) y) volume a b := by
  simp only [transition_eq_integral_threshold]
  exact ⟨(int_107 x y a b).integral_prod_left, (int_107 x y b a).integral_prod_left⟩

theorem pairing_eq_integral_add_boundary {x : Mri_100 L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : Mri_100 L) : matrix_family_bilinear_form x y = -R * y.mul_volume_ball_le_lintegral_of_circle_average + ∫ a in -R..R, matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y := by
  have range : ∀ᵐ p ∂theta_add_two_smul x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_joint_measure]; exact ae_mem_interval_of_step_bounds h₁ h₂)
  have inner : ∀ᵐ p ∂theta_add_two_smul x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [transition_eq_integral_threshold]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (int_107 x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_coordinate_product x y) ((integrable_snd_1 x y).const_mul R),
    integral_const_mul, ← integral_snd_eq, ← independent_sum_matrix_estimate]
  ring

end Mri_100

end Ari_102
