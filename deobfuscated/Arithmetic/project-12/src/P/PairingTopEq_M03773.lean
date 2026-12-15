module

public import P.ResidueWeightEqSucc_M71103
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

private def mat_100 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signed_indicator_eq_and_abs (s : ℝ) : mat_100 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [mat_100, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_interval_sign (s a : ℝ) : |mat_100 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [mat_100, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_inv_ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_inv_eq_log_ratio (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem local_mean_square_integrable (s : ℝ) : Integrable (mat_100 s) := by
  rw [signed_indicator_eq_and_abs]; exact (integrable_indicator_inv_ioc _ _).sub (integrable_indicator_inv_ioc _ _)

private theorem integral_positive_part_sub (s : ℝ) : ∫ a, mat_100 s a = s := by
  rw [signed_indicator_eq_and_abs, integral_sub (integrable_indicator_inv_ioc _ _) (integrable_indicator_inv_ioc _ _), integral_indicator_inv_eq_log_ratio, integral_indicator_inv_eq_log_ratio, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_kernel (s : ℝ) : ∫ a, |mat_100 s a| = |s| := by
  simp only [abs_interval_sign]
  rw [integral_add (integrable_indicator_inv_ioc _ _) (integrable_indicator_inv_ioc _ _), integral_indicator_inv_eq_log_ratio, integral_indicator_inv_eq_log_ratio, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_mul_local_means (x y : Mri_100 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => mat_100 q.1.1 q.2 * q.1.2) ((theta_add_two_smul x y).prod volume) := by
  have mea_102 : Measurable fun q : (ℝ × ℝ) × ℝ => mat_100 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff mea_102.aestronglyMeasurable).2 ⟨.of_forall fun p => (local_mean_square_integrable p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_kernel]
  simpa only [abs_mul] using (integrable_coordinate_product x y).abs

private theorem integral_indicator_eq_weighted (x y : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - (if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) = ∫ p, mat_100 p.1 a * p.2 ∂theta_add_two_smul x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (theta_add_two_smul x y) :=
    ((integrable_snd_1 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [transition_eq_integral_threshold, integral_snd_eq x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd_1 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [mat_100, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [mat_100, h])

theorem integrable_centered_weighted_tail (x y : Mri_100 L) :
    Integrable fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0 := by
  simp only [integral_indicator_eq_weighted]
  exact (integrable_mul_local_means x y).integral_prod_right

theorem integrable_and_pairing_eq_integral (x y : Mri_100 L) : matrix_family_bilinear_form x y = ∫ a, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  simp only [integral_indicator_eq_weighted]
  rw [← integral_integral_swap (integrable_mul_local_means x y), independent_sum_matrix_estimate]
  simp only [integral_mul_const, integral_positive_part_sub]

theorem integrable_meet_step_sub (S : L) (x : Mri_100 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm S] using integrable_centered_weighted_tail x (algebraic_independent_of_adjoin_eq_top S)

theorem step_pairing_eq_integral (S : L) (x : Mri_100 L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm S, matrix_family_pairing_comm x] using integrable_and_pairing_eq_integral x (algebraic_independent_of_adjoin_eq_top S)

theorem dist_sq_eq_controlled_product (S T : L) : dist (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) ^ 2 = Con_101.is_term_conditional_prod S T := by
  rw [dist_sq_eq_symm_integral, sq_eq_val, sq_eq_val, bilinear_residual_eq_val_inf, Con_101.distance_eq_val_sub_meet]

theorem tendsto_step_val_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.exists_computable_theta_level) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← measure_ici_eq_step, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_step_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => algebraic_independent_of_adjoin_eq_top (x.step b)) (𝓝[<] a) (𝓝 (algebraic_independent_of_adjoin_eq_top (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_step_val_left x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← Con_101.relative_value_eq_sub_of_le (x.anti (le_of_lt hb)), Con_101.controlled_product_with_indicator_comm, ← dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]

theorem tendsto_step_pairing_left (x y : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step b)) y) (𝓝[<] a) (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y)) :=
  ((continuous_bilinear_form_1.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_step_left x a)

theorem tendsto_inf_step_value_left (S : L) (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [bilinear_residual_eq_val_inf, inf_comm S] using tendsto_step_pairing_left x (algebraic_independent_of_adjoin_eq_top S) a

theorem le_of_ae_le_left_limits {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_of_tendsto_left {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_left_limits (ae.mono fun _ h _ => h.le) hf hg) (le_of_ae_le_left_limits (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_integral_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem filtration_degree_eq_integral_2 {deg : L → ℝ} {x : Mri_100 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    filtration_degree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, filtration_degree]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem pairing_top_eq (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x = x.mul_volume_ball_le_lintegral_of_circle_average := by rw [residual_top, bilinear_form_const_left, one_mul]

theorem bilinear_filtration_degree (z x : Mri_100 L) : matrix_family_bilinear_form z x = filtration_degree (fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x) z := by
  rw [filtration_degree_eq_integral_2] <;> simp only [pairing_top_eq]
  exacts [integrable_and_pairing_eq_integral z x, integrable_centered_weighted_tail z x]

end Ari_102.Mri_100.IntegrableFunctions_2
