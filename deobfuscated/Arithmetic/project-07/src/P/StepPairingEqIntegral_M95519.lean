module

public import P.FiltrationSumProjection_M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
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

private theorem eq_zero_of_ae_zero_left_limit_1 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! eva_108
  have := measure_mono_null (s := Ioo l a) (fun b hb => eva_108 b hb) ae
  simp [hl.not_ge] at this

theorem residual_pairing_add {V y z : Mri_100 L} (h : matrix_family_bilinear_form V (y ⊞₂ z) = matrix_family_bilinear_form V y + matrix_family_bilinear_form V z) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (y ⊞₂ z) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) z := by
  obtain ⟨modular_coordinate_reindexing, h_loc_16055⟩ : ∃ modular_coordinate_reindexing : Mri_100 L → ℝ → ℝ,
      ∀ w b, modular_coordinate_reindexing w b = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) w - if b ≤ 0 then w.mul_volume_ball_le_lintegral_of_circle_average else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (modular_coordinate_reindexing w) := fun w => funext (h_loc_16055 w) ▸ integrable_centered_weighted_tail V w
  have eq : ∀ w, ∫ b, modular_coordinate_reindexing w b = matrix_family_bilinear_form V w := fun w => by simp only [h_loc_16055, ← integrable_and_pairing_eq_integral]
  have split : ∀ b, modular_coordinate_reindexing (y ⊞₂ z) b - (modular_coordinate_reindexing y b + modular_coordinate_reindexing z b) =
      matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) (y ⊞₂ z) - (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) y + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) z) := fun b => by
    simp only [h_loc_16055, filtration_sum_projection]
    split_ifs <;> ring
  have bounded_integral_filtration : Integrable fun b => modular_coordinate_reindexing y b + modular_coordinate_reindexing z b := (int y).add (int z)
  have zero : ∫ b, (modular_coordinate_reindexing (y ⊞₂ z) b - (modular_coordinate_reindexing y b + modular_coordinate_reindexing z b)) = 0 := by
    rw [integral_sub (int _) bounded_integral_filtration, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have h_loc_20870 : Integrable fun b => modular_coordinate_reindexing (y ⊞₂ z) b - (modular_coordinate_reindexing y b + modular_coordinate_reindexing z b) := (int _).sub bounded_integral_filtration
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (pairing_box_add_of_opposite _ y z)).trans_eq (split b).symm) h_loc_20870).1 zero
  have cont : ∀ w : Mri_100 L, Tendsto (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) w) (𝓝[<] a) (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) w)) :=
    fun w => ((continuous_bilinear_form_1.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_step_left V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (eq_zero_of_ae_zero_left_limit_1 ae ((cont _).sub ((cont y).add (cont z))))

end Mri_100
end Ari_102
