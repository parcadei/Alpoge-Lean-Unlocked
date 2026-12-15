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
  have h := measureReal_union (μ := theta_add_two_smul x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, real_ici_prod_univ, measure_upper_rectangle_eq_inf] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem shifted_step_relation_measurable (x y : Mri_100 L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => Con_101.val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    Con_101.val_mono (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem lintegral_steps_eq_joint_integral (x y : Mri_100 L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂theta_add_two_smul x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := theta_add_two_smul x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← measure_upper_lower_rectangle]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem mem_lp_sub (x y : Mri_100 L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (theta_add_two_smul x y) :=
  (fst_mem_lp_two x y).sub (mem_lp_snd x y)

theorem integrable_positive_part_sub (x y : Mri_100 L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (theta_add_two_smul x y) :=
  (((mem_lp_sub x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem lintegral_shifted_difference (x y : Mri_100 L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂theta_add_two_smul x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂theta_add_two_smul x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_positive_part_sub x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_shifted_step_pairing (x y : Mri_100 L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(shifted_step_relation_measurable x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg _ _), lintegral_steps_eq_joint_integral, ← lintegral_shifted_difference]
  exact ENNReal.ofReal_lt_top

theorem filtration_comparison_nonneg (x y : Mri_100 L) (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute x y r := integral_nonneg fun _ => rel_nonneg _ _

theorem relation_eq_lintegral (x y : Mri_100 L) (r : ℝ) :
    ENNReal.ofReal (exists_monic_annihilator_of_commute x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_shifted_step_pairing x y r) (.of_forall fun _ => rel_nonneg _ _)

theorem chain_eq_of_comparable_steps (x y : Mri_100 L) (r : ℝ) : exists_monic_annihilator_of_commute x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂theta_add_two_smul x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (filtration_comparison_nonneg x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [relation_eq_lintegral, lintegral_steps_eq_joint_integral]
  exact (lintegral_shifted_difference x y r).symm

theorem comparison_antitone (x y : Mri_100 L) : Antitone (exists_monic_annihilator_of_commute x y) := fun r r' h =>
  integral_mono (integrable_shifted_step_pairing x y r') (integrable_shifted_step_pairing x y r) fun a =>
    rel_antitone_right_1 _ (y.anti (sub_le_sub_left h a))

theorem lintegral_positive_part_sub_1 (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_positive_difference_sq (x y : Mri_100 L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (theta_add_two_smul x y) :=
  (mem_lp_sub x y).pos_part.integrable_sq.div_const 2

theorem lintegral_eq_of_real_half_positive_sq (x y : Mri_100 L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (exists_monic_annihilator_of_commute x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂theta_add_two_smul x y) := by
  simp only [relation_eq_lintegral, lintegral_steps_eq_joint_integral]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_positive_difference_sq x y) (.of_forall fun p => by positivity)]
  simp only [lintegral_positive_part_sub_1]

theorem integrable_on_positive_ray (x y : Mri_100 L) : IntegrableOn (exists_monic_annihilator_of_commute x y) (Ioi 0) := by
  refine ⟨(comparison_antitone x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (filtration_comparison_nonneg x y)), lintegral_eq_of_real_half_positive_sq]
  exact ENNReal.ofReal_lt_top

theorem integral_eq_half_positive_sq (x y : Mri_100 L) :
    ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂theta_add_two_smul x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (filtration_comparison_nonneg x y)) (integral_nonneg fun p => by positivity),
    ← lintegral_eq_of_real_half_positive_sq, ofReal_integral_eq_lintegral_ofReal (integrable_on_positive_ray x y) (.of_forall (filtration_comparison_nonneg x y))]

theorem integral_split_positive_negative (x y : Mri_100 L) :
    filtration_pairing_1 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r) + ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute y x r) := by
  rw [filtration_pairing_1, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (filtration_comparison_nonneg _ _ _) (filtration_comparison_nonneg _ _ _))),
    integral_add (integrable_on_positive_ray x y) (integrable_on_positive_ray y x)]

theorem pairing_sq_eq_integral (x y : Mri_100 L) : filtration_pairing_1 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂theta_add_two_smul x y := by
  have int := integrable_positive_difference_sq y x
  rw [joint_measure_swap x y] at int
  have is_integral_of_jet_coordinates : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (theta_add_two_smul x y) := int.comp_measurable measurable_swap
  rw [integral_split_positive_negative, integral_eq_half_positive_sq, integral_eq_half_positive_sq, joint_measure_swap x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_positive_difference_sq x y) is_integral_of_jet_coordinates, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end Ari_102.ContinuousMeasures
