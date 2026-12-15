module

public import P.ConvolutionStepLe_M20347
public import P.StepPairingEqIntegral_M95519

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem inf_step_le_sum_step_1 (x y : Mri_100 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [sum_step_eq_finset_sup]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_and_mass_bounds {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y := by
  ext a
  exact Con_101.eq_of_le_of_val_ge (h a) (by rw [← measure_ici_eq_step, ← measure_ici_eq_step, theta_level_eq_2 h hm])

theorem sum_eq_of_projection_add {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) : x ⊞₂ y = z :=
  eq_of_step_and_mass_bounds (convolution_step_le h) (by rwa [filtration_sum_projection])

theorem filtration_add_assoc_of_distrib {x y z : Mri_100 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine sum_eq_of_projection_add (fun s t => ?_) (by simp only [filtration_sum_projection, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [sum_step_eq_finset_sup]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CompleteValuedLattice.inf_sup_of_directed (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := inf_step_le_sum_step_1 y z (c - t - a) t
  have h₃ := inf_step_le_sum_step_1 x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem step_value_tendsto_zero_1 (y : Mri_100 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CompleteValuedLattice.tendsto_val_iinf y.anti
  rwa [y.bot, CompleteValuedLattice.val_bot] at this

theorem filtration_valuation_sum_bound {L' J : Type*} [CompleteValuedLattice L'] [Fintype J] (y : J → Mri_100 L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, paired_integrals_eq_diagonal L - val (s a) ≤ ∑ j, (paired_integrals_eq_diagonal L' - val ((y j).step a))) : IsCompleteFiltration s := by
  have wed_100 : Antitone fun a => val (s a) := fun a b h => val_mono (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine Con_101.eq_of_le_of_val_ge (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_step_val_left (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CompleteValuedLattice.eq_top_of_le_val ?_
    have lim : Tendsto (fun n : ℕ => paired_integrals_eq_diagonal L - ∑ j, (paired_integrals_eq_diagonal L' - val ((y j).step (-n)))) atTop (𝓝 (paired_integrals_eq_diagonal L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_step_neg_nat (y j)).const_sub (paired_integrals_eq_diagonal L')).const_sub (paired_integrals_eq_diagonal L)
    refine le_of_tendsto' lim fun n => ?_
    have := val_mono (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => step_value_tendsto_zero_1 (y j)
    exact ge_of_tendsto' lim fun a => (val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_of_antitone)
      (measurable_id.mul wed_100.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (padic_val_rat_nonneg_of_abs_le_one _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integral_difference_integrable).neg
      (measurable_id.mul (measurable_const.sub wed_100.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (val_le_total _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem projection_coloring_eq_integral (x : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ a, (val (x.step a) - if a ≤ 0 then paired_integrals_eq_diagonal L else 0) := by
  simpa [residual_top, bilinear_form_const_left, paired_integrals_eq_diagonal] using step_pairing_eq_integral ⊤ x

theorem abs_coordinate_le_norm (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ isi_100 x := by
  have h := abs_bilinear_form_le_1 (algebraic_independent_of_adjoin_eq_top (⊤ : L)) x
  have h₁ : isi_100 (algebraic_independent_of_adjoin_eq_top (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (matrix_norm_nonneg _) zero_le_one).1 (by rw [sq_eq_val, one_pow]; exact hm)
  rwa [h₁, residual_top, bilinear_form_const_left, one_mul, one_mul] at h

end Mri_100
end Ari_102
