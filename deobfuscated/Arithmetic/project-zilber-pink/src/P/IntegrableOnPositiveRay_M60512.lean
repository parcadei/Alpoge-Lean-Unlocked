module

public import P.ValMono_M81603

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem measure_upper_lower_rectangle (x y : Mri_100 L) (a b : ℝ) :
    theta_add_two_smul x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), real_ici_prod_univ, measure_upper_rectangle_eq_inf, rel]

theorem shifted_step_relation_measurable (x y : Mri_100 L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => Mri_100.val_mono (x.anti h)).sub <| Antitone.measurable
    fun a b h => Mri_100.val_mono (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem lintegral_steps_eq_joint_integral (x y : Mri_100 L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂theta_add_two_smul x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, theta_add_two_smul x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← measure_upper_lower_rectangle]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂theta_add_two_smul x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem mem_lp_sub (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).sub (mem_lp_snd x y)

theorem integrable_positive_part_sub (x y : Mri_100 L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (theta_add_two_smul x y) :=
  (((mem_lp_sub x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem lintegral_shifted_difference (x y : Mri_100 L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂theta_add_two_smul x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂theta_add_two_smul x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_positive_part_sub x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrable_shifted_step_pairing (x y : Mri_100 L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(shifted_step_relation_measurable x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => rel_nonneg _ _)).2 (by simp [lintegral_steps_eq_joint_integral, ← lintegral_shifted_difference])⟩

theorem filtration_comparison_nonneg (x y : Mri_100 L) (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute x y r :=
  integral_nonneg fun _ => rel_nonneg _ _

theorem relation_eq_lintegral (x y : Mri_100 L) (r : ℝ) :
    ENNReal.ofReal (exists_monic_annihilator_of_commute x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_shifted_step_pairing x y r) (ae_of_all _ fun _ => rel_nonneg _ _)

theorem chain_eq_of_comparable_steps (x y : Mri_100 L) (r : ℝ) : exists_monic_annihilator_of_commute x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂theta_add_two_smul x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (filtration_comparison_nonneg x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    relation_eq_lintegral, lintegral_steps_eq_joint_integral, lintegral_shifted_difference]

theorem comparison_antitone (x y : Mri_100 L) : Antitone (exists_monic_annihilator_of_commute x y) := fun r s h => by
  rw [chain_eq_of_comparable_steps, chain_eq_of_comparable_steps]
  exact integral_mono (integrable_positive_part_sub x y s) (integrable_positive_part_sub x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem lintegral_positive_part_sub_1 (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_positive_difference_sq (x y : Mri_100 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (theta_add_two_smul x y) :=
  (mem_lp_sub x y).pos_part.integrable_sq.div_const 2

theorem lintegral_eq_of_real_half_positive_sq (x y : Mri_100 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (exists_monic_annihilator_of_commute x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂theta_add_two_smul x y) := by
  simp_rw [relation_eq_lintegral, lintegral_steps_eq_joint_integral]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_positive_difference_sq x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [lintegral_positive_part_sub_1]

theorem integrable_on_positive_ray (x y : Mri_100 L) : IntegrableOn (exists_monic_annihilator_of_commute x y) (Ioi 0) :=
  ⟨(comparison_antitone x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (filtration_comparison_nonneg x y))).2
      (by simp [lintegral_eq_of_real_half_positive_sq])⟩

theorem integral_eq_half_positive_sq (x y : Mri_100 L) :
    ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂theta_add_two_smul x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (filtration_comparison_nonneg x y))
    (integral_nonneg fun _ => by positivity), ← lintegral_eq_of_real_half_positive_sq,
    ofReal_integral_eq_lintegral_ofReal (integrable_on_positive_ray x y) (ae_of_all _ (filtration_comparison_nonneg x y))]

theorem integral_split_positive_negative (x y : Mri_100 L) :
    filtration_pairing_1 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r) + ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute y x r) := by
  rw [filtration_pairing_1, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (filtration_comparison_nonneg x y r) (filtration_comparison_nonneg y x r))),
    integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x)]

theorem pairing_sq_eq_integral (x y : Mri_100 L) : filtration_pairing_1 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂theta_add_two_smul x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (theta_add_two_smul x y) :=
    ((mem_lp_snd x y).sub (fst_mem_lp_two x y)).pos_part.integrable_sq.div_const 2
  rw [integral_split_positive_negative, integral_eq_half_positive_sq x y, integral_eq_half_positive_sq y x, joint_measure_swap x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_positive_difference_sq x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end Ari_102.ContinuousMeasures
