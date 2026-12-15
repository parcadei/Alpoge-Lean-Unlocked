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
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem eq_of_step_and_mass_bounds {x y : Mri_100 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) :
    x = y :=
  eq_of_le_of_reverse_weight_le h hm

theorem sum_eq_of_projection_add {x y z : Mri_100 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average) : x ⊞₂ y = z :=
  eq_of_step_and_mass_bounds (convolution_step_le h) (by rw [filtration_sum_projection]; exact hm)

theorem filtration_add_assoc_of_distrib {x y z : Mri_100 L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine sum_eq_of_projection_add (fun a b => ?_) (by simp only [filtration_sum_projection]; linarith)
  rw [sum_step_eq_finset_sup x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [sum_step_eq_finset_sup]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [CompleteValuedLattice.inf_sup_of_directed (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((inf_step_le_sum_step_1 y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem step_value_tendsto_zero_1 (y : Mri_100 L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, CompleteValuedLattice.val_bot] using CompleteValuedLattice.tendsto_val_iinf y.anti

theorem filtration_valuation_sum_bound {L' J : Type*} [CompleteValuedLattice L'] [Fintype J] (y : J → Mri_100 L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, paired_integrals_eq_diagonal L - val (s a) ≤ ∑ j, (paired_integrals_eq_diagonal L' - val ((y j).step a))) : IsCompleteFiltration s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => Con_101.val_mono (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine Con_101.eq_of_le_of_val_ge (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (tendsto_step_val_left (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [Con_101.val_mono (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine CompleteValuedLattice.eq_top_of_le_val (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => paired_integrals_eq_diagonal L - ∑ j, (paired_integrals_eq_diagonal L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => CompleteValuedLattice.tendsto_val_isup_of_monotone (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, Mri_100.top] at h
      simpa [paired_integrals_eq_diagonal] using (tendsto_const_nhds (x := paired_integrals_eq_diagonal L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := paired_integrals_eq_diagonal L')).sub (h j))
    · linarith [lo (-a), Con_101.val_mono (le_iSup s (-a))]
  · refine CompleteValuedLattice.eq_bot_of_val_nonpos_1 (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => step_value_tendsto_zero_1 (y j)
    · exact (Con_101.val_mono (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_of_antitone)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integral_difference_integrable.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem projection_coloring_eq_integral (x : Mri_100 L) :
    x.mul_volume_ball_le_lintegral_of_circle_average = ∫ a, (val (x.step a) - if a ≤ 0 then paired_integrals_eq_diagonal L else 0) := by
  simpa only [pairing_top_eq, top_inf_eq, paired_integrals_eq_diagonal] using step_pairing_eq_integral (⊤ : L) x

theorem abs_coordinate_le_norm (hm : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : |x.mul_volume_ball_le_lintegral_of_circle_average| ≤ isi_100 x := by
  have h := abs_bilinear_form_le_1 (algebraic_independent_of_adjoin_eq_top (⊤ : L)) x
  rwa [pairing_top_eq, (pow_eq_one_iff_of_nonneg (a := isi_100 (algebraic_independent_of_adjoin_eq_top (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((sq_eq_val ⊤).trans hm), one_mul] at h

end Mri_100
end Ari_102
