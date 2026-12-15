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

private theorem signed_indicator_eq_and_abs (s : ℝ) :
    (mat_100 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a) ∧
      ∀ a, |mat_100 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  refine ⟨funext fun a => ?_, fun a => ?_⟩ <;>
    simp only [mat_100, indicator_apply, mem_Ioc, Pi.one_apply] <;>
    rcases le_or_gt a 0 with h | h <;> rcases le_or_gt a s with h' | h' <;>
    simp [h, h', not_lt.2, not_le.2]

private theorem integrable_indicator_inv_ioc (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 <| integrableOn_const measure_Ioc_lt_top.ne

private theorem integral_indicator_inv_eq_log_ratio (a b : ℝ) :
    ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem int_107 (s : ℝ) : Integrable (mat_100 s) := by
  rw [(signed_indicator_eq_and_abs s).1]; exact (integrable_indicator_inv_ioc _ _).sub (integrable_indicator_inv_ioc _ _)

private theorem integral_positive_part_sub (s : ℝ) : ∫ a, mat_100 s a = s := by
  rw [(signed_indicator_eq_and_abs s).1, integral_sub (integrable_indicator_inv_ioc _ _) (integrable_indicator_inv_ioc _ _), integral_indicator_inv_eq_log_ratio,
    integral_indicator_inv_eq_log_ratio, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_kernel (s : ℝ) : ∫ a, |mat_100 s a| = |s| := by
  simp only [(signed_indicator_eq_and_abs s).2]
  rw [integral_add (integrable_indicator_inv_ioc _ _) (integrable_indicator_inv_ioc _ _), integral_indicator_inv_eq_log_ratio, integral_indicator_inv_eq_log_ratio, sub_zero,
    zero_sub, max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_mul_local_means (x y : Mri_100 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => mat_100 q.1.1 q.2 * q.1.2) ((theta_add_two_smul x y).prod volume) := by
  have hm : Measurable fun q : (ℝ × ℝ) × ℝ => mat_100 q.1.1 q.2 * q.1.2 :=
    ((Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst) measurable_const
      measurable_const).sub (Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const)).mul measurable_fst.snd
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun p => (int_107 p.1).mul_const p.2, ?_⟩
  refine (integrable_coordinate_product x y).abs.congr (ae_of_all _ fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, integral_abs_kernel, abs_mul]

private theorem integral_indicator_eq_weighted (x y : Mri_100 L) (a : ℝ) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - (if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) = ∫ p, mat_100 p.1 a * p.2 ∂theta_add_two_smul x y := by
  have h1 : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (theta_add_two_smul x y) := by
    refine ((integrable_snd_1 x y).indicator
      (measurableSet_le (measurable_const (a := a)) measurable_fst)).congr
      (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq]
  have h2 : Integrable (fun p : ℝ × ℝ => if a ≤ 0 then p.2 else 0) (theta_add_two_smul x y) := by
    split_ifs
    exacts [integrable_snd_1 x y, integrable_zero _ _ _]
  have : ∀ p : ℝ × ℝ,
      mat_100 p.1 a * p.2 = (if a ≤ p.1 then p.2 else 0) - if a ≤ 0 then p.2 else 0 := by
    intro p; unfold mat_100; split_ifs <;> ring
  rw [integral_congr_ae (ae_of_all _ this), integral_sub h1 h2, transition_eq_integral_threshold, integral_snd_eq x y]
  split_ifs <;> simp

theorem integrable_centered_weighted_tail (x y : Mri_100 L) :
    Integrable fun a => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0 :=
  (integrable_mul_local_means x y).integral_prod_right.congr (ae_of_all _ fun a => (integral_indicator_eq_weighted x y a).symm)

theorem integrable_and_pairing_eq_integral (x y : Mri_100 L) :
    matrix_family_bilinear_form x y = ∫ a, (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y - if a ≤ 0 then y.mul_volume_ball_le_lintegral_of_circle_average else 0) := by
  calc matrix_family_bilinear_form x y = ∫ p, p.1 * p.2 ∂theta_add_two_smul x y := independent_sum_matrix_estimate x y
    _ = ∫ p, (∫ a, mat_100 p.1 a * p.2) ∂theta_add_two_smul x y := by
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [integral_mul_const, integral_positive_part_sub]
    _ = ∫ a, ∫ p, mat_100 p.1 a * p.2 ∂theta_add_two_smul x y := integral_integral_swap (integrable_mul_local_means x y)
    _ = _ := integral_congr_ae (ae_of_all _ fun a => (integral_indicator_eq_weighted x y a).symm)

theorem integrable_meet_step_sub (S : L) (x : Mri_100 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm] using integrable_centered_weighted_tail x (algebraic_independent_of_adjoin_eq_top S)

theorem step_pairing_eq_integral (S : L) (x : Mri_100 L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [matrix_family_pairing_comm, integrable_and_pairing_eq_integral]
  simp only [bilinear_residual_eq_val_inf, residual_total_eq_val, inf_comm]

theorem dist_sq_eq_controlled_product (S T : L) : dist (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) ^ 2 = Con_101.is_term_conditional_prod S T := by
  have h := bilinear_residual_eq_val_inf S T
  simp only [MetricCone.matrix_family_bilinear_form] at h
  rw [Con_101.distance_eq_val_sub_meet]
  linarith [sq_eq_val S, sq_eq_val T]

private theorem exists_lt_step_val_lt_1 (x : Mri_100 L) (a : ℝ) {u : ℝ} (hu : val (x.step a) < u) :
    ∃ b < a, val (x.step b) < u := by
  obtain ⟨c, hc, hlim⟩ := Con_101.down (fun n : ℕ => x.step (a - 1 / ((n : ℝ) + 1)))
    (fun m n h => x.anti (by gcongr)) ⟨0, by rintro _ ⟨n, rfl⟩; exact padic_val_rat_nonneg_of_abs_le_one _⟩
  have hca : c ≤ x.step a := by
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hb))
    exact (hc n).trans (x.anti (by linarith))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ((val_mono hca).trans_lt hu))).exists
  exact ⟨_, by simp only [sub_lt_self_iff]; positivity, hn⟩

theorem tendsto_step_val_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  refine tendsto_order.2 ⟨fun u hu => eventually_nhdsWithin_of_forall fun b hb =>
    hu.trans_le (val_mono (x.anti (le_of_lt hb))), fun u hu => ?_⟩
  obtain ⟨b, hb, hbu⟩ := exists_lt_step_val_lt_1 x a hu
  filter_upwards [Ioo_mem_nhdsLT hb] with c hc using (val_mono (x.anti hc.1.le)).trans_lt hbu

theorem tendsto_step_left (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => algebraic_independent_of_adjoin_eq_top (x.step b)) (𝓝[<] a) (𝓝 (algebraic_independent_of_adjoin_eq_top (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := ((tendsto_step_val_left x a).sub_const (val (x.step a))).sqrt
  rw [sub_self, Real.sqrt_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
  have hle : x.step a ≤ x.step b := x.anti hb.le
  dsimp only
  rw [← Real.sqrt_sq (dist_nonneg (x := algebraic_independent_of_adjoin_eq_top (x.step b))), dist_sq_eq_controlled_product, Con_101.is_term_conditional_prod,
    sup_eq_left.2 hle, inf_eq_right.2 hle]

theorem tendsto_step_pairing_left (x y : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step b)) y) (𝓝[<] a) (𝓝 (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y)) := by
  have h := tendsto_step_left x a
  simp only [MetricCone.matrix_family_bilinear_form, MetricCone.isi_100]
  exact ((((h.dist tendsto_const_nhds).pow 2).add tendsto_const_nhds).sub
    ((h.dist tendsto_const_nhds).pow 2)).div_const 2

theorem tendsto_inf_step_value_left (S : L) (x : Mri_100 L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [bilinear_residual_eq_val_inf, inf_comm] using tendsto_step_pairing_left x (algebraic_independent_of_adjoin_eq_top S) a

theorem le_of_ae_le_left_limits {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  by_contra! h
  obtain ⟨m, hvm, h_loc_24055⟩ := exists_between h
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    ((hg.eventually (gt_mem_nhds hvm)).and (hf.eventually (lt_mem_nhds h_loc_24055)))
  have := ae_restrict_neBot.2 (by simp [Real.volume_Ioo, mem_Iio.1 hl] : volume (Ioo l a) ≠ 0)
  obtain ⟨b, hb, hfg⟩ := ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := l) (b := a))).and
    (ae_restrict_of_ae ae)).exists
  exact ((hsub hb).1.trans (hsub hb).2).not_ge (hfg hb.2)

theorem eq_of_tendsto_left {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_le_left_limits (ae.mono fun _ h _ => h.le) hf hg)
    (le_of_ae_le_left_limits (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_integral_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 (le_antisymm (integral_mono_ae hf hg le) h)

theorem filtration_degree_eq_integral_2 {deg : L → ℝ} {x : Mri_100 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    filtration_degree deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [filtration_degree, ← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [not_le.2 (mem_Ioi.1 ha)]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem pairing_top_eq (x : Mri_100 L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top ⊤) x = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [residual_top, bilinear_form_const_left, one_mul]

theorem bilinear_filtration_degree (z x : Mri_100 L) : matrix_family_bilinear_form z x = filtration_degree (fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x) z := by
  have h := filtration_degree_eq_integral_2 (deg := fun S => matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x) (x := z)
    (by simpa only [pairing_top_eq] using integrable_centered_weighted_tail z x)
  simp only [pairing_top_eq] at h
  rw [h, integrable_and_pairing_eq_integral]

end Ari_102.Mri_100.IntegrableFunctions_2
