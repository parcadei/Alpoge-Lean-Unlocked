module

public import P.StepPairingEqIntegral_M95519
public import P.ConvolutionStepLe_M20347

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace Mri_100
open MetricCone Con_101
variable {L : Type*} [CompleteValuedLattice L]

private theorem step_difference_ae_eq (x : Mri_100 L) : (fun a => val (x.step a) - if a ≤ 0 then paired_integrals_eq_diagonal L else 0) =ᵐ[volume]
    fun a => val (x.step a) - if a < 0 then paired_integrals_eq_diagonal L else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

theorem integrable_step_sub_indicator (x : Mri_100 L) : Integrable fun a => val (x.step a) - if a < 0 then paired_integrals_eq_diagonal L else 0 := by
  refine Integrable.congr ?_ (step_difference_ae_eq x)
  simpa only [top_inf_eq, paired_integrals_eq_diagonal] using integrable_meet_step_sub ⊤ x

theorem filtration_invariant_eq_integral (x : Mri_100 L) : x.mul_volume_ball_le_lintegral_of_circle_average = ∫ a, (val (x.step a) - if a < 0 then paired_integrals_eq_diagonal L else 0) := by
  rw [← integral_congr_ae (step_difference_ae_eq x)]
  simpa only [top_inf_eq, paired_integrals_eq_diagonal, residual_top, bilinear_form_const_left, one_mul] using step_pairing_eq_integral ⊤ x

theorem value_mono_of_step_le {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) : x.mul_volume_ball_le_lintegral_of_circle_average ≤ y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [eq_integral_fst x y, integral_snd_eq x y]
  exact integral_mono_ae (integrable_fst_joint_measure x y) (integrable_snd_1 x y) (joint_measure_ae_le h)

theorem integrable_rel_step (x y : Mri_100 L) : Integrable fun a => rel (x.step a) (y.step a) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step a) := fun a b h => val_mono (inf_le_inf (x.anti h) (y.anti h))
  refine ((integrable_step_sub_indicator x).abs.add (integrable_step_sub_indicator y).abs).mono'
    (m₁.measurable.sub m₂.measurable).aestronglyMeasurable (.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rel_nonneg _ _), Pi.add_apply]
  split_ifs with h
  · have h₁ := rel_monotone_left (le_top : x.step a ≤ ⊤) (y.step a)
    rw [rel, rel, top_inf_eq] at h₁
    have h₂ := neg_le_abs (val (y.step a) - paired_integrals_eq_diagonal L)
    rw [rel, paired_integrals_eq_diagonal] at *
    linarith [abs_nonneg (val (x.step a) - val (⊤ : L))]
  · rw [rel, sub_zero, sub_zero]
    linarith [le_abs_self (val (x.step a)), abs_nonneg (val (y.step a)), padic_val_rat_nonneg_of_abs_le_one (x.step a ⊓ y.step a)]

theorem integral_rel_steps_le_dist (hm : paired_integrals_eq_diagonal L = 1) (x y : Mri_100 L) : ∫ a, rel (x.step a) (y.step a) ≤ dist x y := by
  have : IsProbabilityMeasure (theta_add_two_smul x y) := isProbabilityMeasure_iff_real.2 (by rw [pair_measure_univ, hm])
  have mem : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (theta_add_two_smul x y) := (fst_mem_lp_two x y).sub (mem_lp_snd x y)
  have var := ProbabilityTheory.variance_nonneg (fun p : ℝ × ℝ => |p.1 - p.2|) (theta_add_two_smul x y)
  rw [ProbabilityTheory.variance_eq_sub (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 _ from mem.abs)] at var
  simp only [Pi.pow_apply, sq_abs, ← frame_dist_sq_eq_integral] at var
  rw [← integral_positive_gap_eq_step_integral]
  calc ∫ p, max (p.1 - p.2) 0 ∂theta_add_two_smul x y ≤ ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y :=
        integral_mono (mem.integrable one_le_two).pos_part (mem.integrable one_le_two).abs
          fun p => max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ dist x y := (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith) dist_nonneg)

theorem continuous_at_step_of_no_atom (x : Mri_100 L) {a : ℝ} (ha : x.exists_computable_theta_level {a} = 0) :
    ContinuousAt (fun b => val (x.step b)) a := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_step_val_left x a, ?_⟩
  have lim := tendsto_measure_biInter_gt (μ := x.exists_computable_theta_level) (a := a) (s := fun r => Icc a r)
    (fun _ _ => measurableSet_Icc.nullMeasurableSet) (fun i j _ h => Icc_subset_Icc_right h)
    ⟨a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > a, Icc a r = {a} := by
    ext s
    simp only [mem_iInter, mem_Icc, mem_singleton_iff]
    exact ⟨fun h => le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb => (h b hb).2) (h (a + 1) (by simp)).1,
      fun h r hr => ⟨h.ge, h.le.trans hr.le⟩⟩
  rw [e, ha] at lim
  have lim' : Tendsto (fun r => val (x.step a) - x.exists_computable_theta_level.real (Icc a r)) (𝓝[>] a) (𝓝 (val (x.step a))) := by
    simpa [Measure.real] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (val (x.step a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim' tendsto_const_nhds (.of_forall fun r => ?_) ?_
  · rw [← measure_ici_eq_step, ← measure_ici_eq_step, sub_le_iff_le_add]
    refine (measureReal_mono fun s hs => ?_).trans (measureReal_union_le _ _)
    exact (le_total r s).imp id fun h => ⟨hs, h⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr using val_mono (x.anti (le_of_lt hr))

theorem step_value_tendsto_zero (y : Mri_100 L) : Tendsto (fun n : ℕ => val (y.step n)) atTop (𝓝 0) := by
  have anti : Antitone fun n : ℕ => y.step n := fun m n h => y.anti (Nat.cast_le.2 h)
  obtain ⟨b, hb, lim⟩ := Con_101.down _ anti ⟨0, by rintro _ ⟨n, rfl⟩; exact padic_val_rat_nonneg_of_abs_le_one _⟩
  have bot : b = ⊥ := by
    refine le_bot_iff.1 (y.bot ▸ le_iInf fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact (hb n).trans (y.anti hn)
  rwa [bot, CompleteValuedLattice.val_bot] at lim

theorem filtration_value_difference_bound {L' : Type*} [CompleteValuedLattice L'] {κ : Type*} [Fintype κ] {f : (κ → L) → L'} (mono : Monotone f)
    (top : f ⊤ = ⊤) (bot : f ⊥ = ⊥)
    (short : ∀ U V, V ≤ U → val (f U) - val (f V) ≤ ∑ i, (val (U i) - val (V i))) (y : κ → Mri_100 L) :
    IsCompleteFiltration fun a => f fun i => (y i).step a := by
  have anti : Antitone fun a => f fun i => (y i).step a := fun a b h => mono fun i => (y i).anti h
  have mea_102 : Measurable fun a => val (f fun i => (y i).step a) :=
    Antitone.measurable fun a b h => val_mono (anti h)
  have high : ∀ a, val (f fun i => (y i).step a) ≤ ∑ i, val ((y i).step a) := fun a => by
    simpa [bot, CompleteValuedLattice.val_bot] using short (fun i => (y i).step a) ⊥ bot_le
  have low : ∀ a, paired_integrals_eq_diagonal L' - val (f fun i => (y i).step a) ≤ ∑ i, (paired_integrals_eq_diagonal L - val ((y i).step a)) := fun a => by
    simpa only [top, paired_integrals_eq_diagonal, Pi.top_apply] using short ⊤ (fun i => (y i).step a) le_top
  refine ⟨anti, fun a => eq_of_le_of_val_ge (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_,
    CompleteValuedLattice.eq_top_of_le_val ?_, CompleteValuedLattice.eq_bot_of_val_nonpos_1 ?_, ?_, ?_⟩
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_step_val_left (y i) a).sub_const (val ((y i).step a))).const_add (val (f fun i => (y i).step a))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have h₁ := short (fun i => (y i).step b) (fun i => (y i).step a) fun i => (y i).anti (le_of_lt hb)
    have h₂ := val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => f fun i => (y i).step b) b hb)
    linarith
  · have lim := (tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_step_neg_nat (y i)).const_sub (paired_integrals_eq_diagonal L)).const_sub (paired_integrals_eq_diagonal L')
    simp only [sub_self, Finset.sum_const_zero, sub_zero] at lim
    refine le_of_tendsto' lim fun n => ?_
    linarith [low (-n), val_mono (le_iSup (fun a => f fun i => (y i).step a) (-n))]
  · have lim := tendsto_finsetSum Finset.univ fun i _ => step_value_tendsto_zero (y i)
    rw [Finset.sum_const_zero] at lim
    exact ge_of_tendsto' lim fun n => (val_mono (iInf_le (fun a => f fun i => (y i).step a) n)).trans (high n)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integrable_of_antitone)
      (measurable_id.mul mea_102).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ha) (padic_val_rat_nonneg_of_abs_le_one _)), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (high a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (y i).integral_difference_integrable).neg
      (measurable_id.mul (mea_102.const_sub _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha)
      (sub_nonneg.2 (val_le_total _))), Pi.neg_apply, ← Finset.mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (low a) (le_of_lt ha))

end Mri_100
end Ari_102
