module

public import P.IntegrableOnPositiveRay_M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 Mri_100
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_pairing_nonneg (x y : Mri_100 L) : 0 ≤ filtration_pairing_1 x y := Real.sqrt_nonneg _

theorem filtration_defect_zero_of_shift_le {x y : Mri_100 L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : exists_monic_annihilator_of_commute x y r = 0 := by
  simp [Mri_100.exists_monic_annihilator_of_commute, Con_101.ree_100 (h _)]

theorem filtration_pairing_self (x : Mri_100 L) : filtration_pairing_1 x x = 0 := by
  rw [filtration_pairing_1, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [filtration_defect_zero_of_shift_le fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem annihilator_triangle (x y z : Mri_100 L) (r r' : ℝ) : exists_monic_annihilator_of_commute x z (r + r') ≤ exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y z r' := by
  have h2 := (integrable_shifted_step_pairing y z r').comp_sub_right r
  unfold Mri_100.exists_monic_annihilator_of_commute
  rw [← integral_sub_right_eq_self (fun a => Con_101.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_shifted_step_pairing x y r) h2]
  refine integral_mono (integrable_shifted_step_pairing x z _) ((integrable_shifted_step_pairing x y r).add h2) fun a => ?_
  simpa only [sub_sub] using Con_101.rel_triangle_1 (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem integrated_filtration_defect_triangle (x y z : Mri_100 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute y z r := by
  have key : ∀ (u v : Mri_100 L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (exists_monic_annihilator_of_commute u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : Mri_100 L) {c : ℝ}, 0 < c → IntegrableOn (fun r => exists_monic_annihilator_of_commute u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (exists_monic_annihilator_of_commute u v) 0 hc).2 (by
      simpa using integrable_on_positive_ray u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrable_on_positive_ray x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := annihilator_triangle x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem filtration_sq_triangle_weighted (x y z : Mri_100 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtration_pairing_1 x z ^ 2 ≤ s⁻¹ * filtration_pairing_1 x y ^ 2 + t⁻¹ * filtration_pairing_1 y z ^ 2 := by
  simp only [integral_split_positive_negative]
  linarith [integrated_filtration_defect_triangle x y z hs ht h, integrated_filtration_defect_triangle z y x ht hs (by linarith)]

private theorem step_le_of_pairing_eq_zero {x y : Mri_100 L} (h : filtration_pairing_1 x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (mem_lp_sub x y).integrable_sq).1 (by rw [← pairing_sq_eq_integral, h]; norm_num)
  have hd : theta_add_two_smul x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact Con_101.le_of_rel_nonpos (ENNReal.ofReal_eq_zero.1 ((measure_upper_lower_rectangle x y a a).symm.trans hd))

theorem eq_of_filtration_pairing_zero {x y : Mri_100 L} (h : filtration_pairing_1 x y = 0) : x = y :=
  Mri_100.ext (funext fun a => le_antisymm (step_le_of_pairing_eq_zero h a)
    (step_le_of_pairing_eq_zero (by simpa only [filtration_pairing_1, add_comm] using h) a))

theorem filtration_pairing_triangle (x y z : Mri_100 L) : filtration_pairing_1 x z ≤ filtration_pairing_1 x y + filtration_pairing_1 y z := by
  rcases (filtration_pairing_nonneg x y).eq_or_lt with h0 | ha
  · simp [eq_of_filtration_pairing_zero h0.symm, filtration_pairing_self]
  rcases (filtration_pairing_nonneg y z).eq_or_lt with h0 | hb
  · simp [eq_of_filtration_pairing_zero h0.symm, filtration_pairing_self]
  have hab := add_pos ha hb
  have key := filtration_sq_triangle_weighted x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (filtration_pairing_1 x y), sq (filtration_pairing_1 y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [filtration_pairing_nonneg x z]

theorem measurable_controlled_step_product (x y : Mri_100 L) : Measurable fun a => is_term_conditional_prod (x.step a) (y.step a) := by
  simpa only [derivation_correction_formula, sub_zero, Pi.add_def] using (shifted_step_relation_measurable x y 0).add (shifted_step_relation_measurable y x 0)

private theorem of_real_abs_eq_positive_add_negative (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem lintegral_step_distance (x y : Mri_100 L) :
    ∫⁻ a, ENNReal.ofReal (is_term_conditional_prod (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂theta_add_two_smul x y := by
  have e1 := lintegral_steps_eq_joint_integral x y 0
  have e2 := lintegral_steps_eq_joint_integral y x 0
  have h0 := shifted_step_relation_measurable x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [joint_measure_swap, lintegral_map hm measurable_swap] at e2
  simp_rw [derivation_correction_formula, of_real_abs_eq_positive_add_negative, ENNReal.ofReal_add (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_step_product (x y : Mri_100 L) : Integrable fun a => is_term_conditional_prod (x.step a) (y.step a) := by
  exact ((integrable_shifted_step_pairing x y 0).add (integrable_shifted_step_pairing y x 0)).congr
    (.of_forall fun a => by simp [derivation_correction_formula])

theorem integral_step_distance_eq_integral_abs_sub (x y : Mri_100 L) : ∫ a, is_term_conditional_prod (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => controlled_product_nonneg_1 _ _)
      (measurable_controlled_step_product x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), lintegral_step_distance]

theorem integral_sq_le_measure_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integrable_step_distance_bound (x y : Mri_100 L) : ∫ a, is_term_conditional_prod (x.step a) (y.step a) ≤ √(paired_integrals_eq_diagonal L) * filtration_pairing_1 x y := by
  have h := integral_sq_le_measure_mul (mem_lp_sub x y).norm
  simp only [Real.norm_eq_abs, sq_abs, pair_measure_univ] at h
  rw [← pairing_sq_eq_integral] at h
  rw [← Real.sqrt_sq (filtration_pairing_nonneg x y), ← Real.sqrt_mul CompleteValuedLattice.paired_integrals_nonneg, integral_step_distance_eq_integral_abs_sub]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end Ari_102.ContinuousMeasures
