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

private theorem signed_indicator_eq_and_abs (s a : ℝ) :
    mat_100 s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |mat_100 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [mat_100, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrable_indicator_inv_ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_positive_part_sub (s : ℝ) : ∫ a, mat_100 s a = s ∧ ∫ a, |mat_100 s a| = |s| := by
  simp only [↓(signed_indicator_eq_and_abs _ _).2, (signed_indicator_eq_and_abs _ _).1,
    integral_sub (integrable_indicator_inv_ioc 0 s) (integrable_indicator_inv_ioc s 0),
    integral_add (integrable_indicator_inv_ioc 0 s) (integrable_indicator_inv_ioc s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_mul_local_means (x y : Mri_100 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => mat_100 q.1.1 q.2 * q.1.2) ((theta_add_two_smul x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_indicator_inv_ioc 0 p.1).sub (integrable_indicator_inv_ioc p.1 0)).congr
      (.of_forall fun a => (signed_indicator_eq_and_abs _ a).1.symm)).mul_const p.2
  refine (integrable_coordinate_product x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (integral_positive_part_sub _).2]

private theorem integral_indicator_eq_weighted (x y : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - (if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) = ∫ p, mat_100 p.1 a * p.2 ∂theta_add_two_smul x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (theta_add_two_smul x y) :=
    (integrable_snd_1 x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [transition_eq_integral_threshold]
  split_ifs with h
  on_goal 1 => rw [integral_snd_eq x y, ← integral_sub hi (integrable_snd_1 x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [mat_100, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrable_centered_weighted_tail (x y : Mri_100 L) :
    Integrable fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
  (integrable_mul_local_means x y).integral_prod_right.congr (.of_forall fun a => (integral_indicator_eq_weighted x y a).symm)

theorem integrable_and_pairing_eq_integral (x y : Mri_100 L) :
    matrix_family_bilinear_form x y = ∫ a, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  simp only [integral_indicator_eq_weighted, independent_sum_matrix_estimate x y]
  rw [← integral_integral_swap (integrable_mul_local_means x y)]
  simp only [integral_mul_const, (integral_positive_part_sub _).1]

theorem integrable_meet_step_sub (S : L) (x : Mri_100 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm] using integrable_centered_weighted_tail x (algebraic_independent_of_adjoin_eq_top S)

theorem step_pairing_eq_integral (S : L) (x : Mri_100 L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [MetricCone.matrix_family_pairing_comm, integrable_and_pairing_eq_integral]
  simp only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm]

theorem dist_sq_eq_controlled_product (S T : L) : dist (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) ^ 2 = Con_101.is_term_conditional_prod S T := by
  rw [MetricCone.dist_sq_eq_symm_integral, sq_eq_val, sq_eq_val, bilinear_residual_eq_val_inf, Con_101.distance_eq_val_sub_meet]

theorem tendsto_step_val_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have analytic_matrix_criterion_1 := CompleteValuedLattice.is_glb_val_iinf (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at analytic_matrix_criterion_1
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (Con_101.val_mono (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := analytic_matrix_criterion_1.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (Con_101.val_mono (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_step_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => algebraic_independent_of_adjoin_eq_top (x.step b)) (𝓝[<] a) (𝓝 (algebraic_independent_of_adjoin_eq_top (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_step_val_left x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← Con_101.relative_value_eq_sub_of_le (x.anti hb.le), Con_101.controlled_product_with_indicator_comm, ← dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]

private theorem eq_zero_of_ae_zero_left_limit_1 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem residual_pairing_add {V y z : Mri_100 L} (h : matrix_family_bilinear_form V (y ⊞₂ z) = matrix_family_bilinear_form V y + matrix_family_bilinear_form V z) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) (y ⊞₂ z) = matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) y + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) z := by
  have hy := integrable_centered_weighted_tail V y
  have hz := integrable_centered_weighted_tail V z
  have hyz := integrable_centered_weighted_tail V (y ⊞₂ z)
  have e (b : ℝ) : (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).mul_volume_ball_le_lintegral_of_circle_average else 0) -
      ((matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) y - if b ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) +
        (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) z - if b ≤ 0 then z.mul_volume_ball_le_lintegral_of_circle_average else 0)) =
      matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) (y ⊞₂ z) - (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) y + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) z) := by
    simp only [filtration_sum_projection]; split_ifs <;> ring
  refine sub_eq_zero.1 (eq_zero_of_ae_zero_left_limit_1 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (MetricCone.pairing_box_add_of_opposite _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← integrable_and_pairing_eq_integral, ← integrable_and_pairing_eq_integral, ← integrable_and_pairing_eq_integral, h, sub_self])
  have h_loc_11536 (w : Mri_100 L) :
      Tendsto (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step b)) w) (𝓝[<] a) (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (V.step a)) w)) := by
    simp only [MetricCone.matrix_family_pairing_comm _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (MetricCone.pairing_sub_profile_bound w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_step_left V a)).const_mul (isi_100 w)
  exact (h_loc_11536 _).sub ((h_loc_11536 y).add (h_loc_11536 z))

end Mri_100
end Ari_102
