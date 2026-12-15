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
  simp only [exists_monic_annihilator_of_commute, fun a => ree_100 (h a), integral_zero]

theorem filtration_pairing_self (x : Mri_100 L) : filtration_pairing_1 x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    filtration_defect_zero_of_shift_le fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using integral_split_positive_negative x x

theorem annihilator_triangle (x y z : Mri_100 L) (r r' : ℝ) : exists_monic_annihilator_of_commute x z (r + r') ≤ exists_monic_annihilator_of_commute x y r + exists_monic_annihilator_of_commute y z r' := by
  have shift : exists_monic_annihilator_of_commute y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_shifted_step_pairing y z r').comp_sub_right r
  rw [shift, exists_monic_annihilator_of_commute, exists_monic_annihilator_of_commute, ← integral_add (integrable_shifted_step_pairing x y r) int]
  refine integral_mono (integrable_shifted_step_pairing x z _) ((integrable_shifted_step_pairing x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_triangle_1 _ _ _

theorem integrated_filtration_defect_triangle (x y z : Mri_100 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute y z r := by
  have int : ∀ (x y : Mri_100 L) {s : ℝ}, 0 < s → IntegrableOn (fun r => exists_monic_annihilator_of_commute x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (exists_monic_annihilator_of_commute x y) 0 hs).2 (by simpa using integrable_on_positive_ray x y)
  have scale : ∀ (x y : Mri_100 L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y r = ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (exists_monic_annihilator_of_commute x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrable_on_positive_ray x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := annihilator_triangle x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem filtration_sq_triangle_weighted (x y z : Mri_100 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtration_pairing_1 x z ^ 2 ≤ s⁻¹ * filtration_pairing_1 x y ^ 2 + t⁻¹ * filtration_pairing_1 y z ^ 2 := by
  have h₁ := integrated_filtration_defect_triangle x y z hs ht h
  have h₂ := integrated_filtration_defect_triangle z y x ht hs (by linarith)
  simp only [integral_split_positive_negative]
  linarith

theorem filtration_pairing_triangle (x y z : Mri_100 L) : filtration_pairing_1 x z ≤ filtration_pairing_1 x y + filtration_pairing_1 y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = filtration_pairing_1 x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = filtration_pairing_1 y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [filtration_pairing_nonneg x y]
  have b₀ : 0 < b := by linarith [filtration_pairing_nonneg y z]
  have le : filtration_pairing_1 x z ^ 2 ≤ (a + b) ^ 2 :=
    calc filtration_pairing_1 x z ^ 2 ≤ (a / (a + b))⁻¹ * filtration_pairing_1 x y ^ 2 + (b / (a + b))⁻¹ * filtration_pairing_1 y z ^ 2 :=
          filtration_sq_triangle_weighted x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact filtration_pairing_nonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_controlled_step_product (x y : Mri_100 L) : Measurable fun a => is_term_conditional_prod (x.step a) (y.step a) := by
  simpa only [derivation_correction_formula, sub_zero] using (shifted_step_relation_measurable x y 0).fun_add (shifted_step_relation_measurable y x 0)

theorem lintegral_step_distance (x y : Mri_100 L) :
    ∫⁻ a, ENNReal.ofReal (is_term_conditional_prod (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂theta_add_two_smul x y := by
  have h₁ := lintegral_steps_eq_joint_integral x y 0
  have h₂ := lintegral_steps_eq_joint_integral y x 0
  have m₁ := shifted_step_relation_measurable x y 0
  rw [joint_measure_swap x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [derivation_correction_formula, fun a b => ENNReal.ofReal_add (rel_nonneg (L := L) a b) (rel_nonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_step_product (x y : Mri_100 L) : Integrable fun a => is_term_conditional_prod (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_shifted_step_pairing x y 0).add (integrable_shifted_step_pairing y x 0)
  simpa only [derivation_correction_formula, sub_zero] using int

theorem integral_step_distance_eq_integral_abs_sub (x y : Mri_100 L) : ∫ a, is_term_conditional_prod (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂theta_add_two_smul x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => controlled_product_nonneg_1 _ _) (integrable_step_product x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), lintegral_step_distance]

theorem integral_sq_le_measure_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have exists_hermitian_quadratic_potential : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero exists_hermitian_quadratic_potential
  rw [discrim] at this
  linarith

theorem integrable_step_distance_bound (x y : Mri_100 L) : ∫ a, is_term_conditional_prod (x.step a) (y.step a) ≤ √(paired_integrals_eq_diagonal L) * filtration_pairing_1 x y := by
  have cs := integral_sq_le_measure_mul (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (theta_add_two_smul x y) from (mem_lp_sub x y).abs)
  simp only [sq_abs, ← pairing_sq_eq_integral, pair_measure_univ] at cs
  rw [integral_step_distance_eq_integral_abs_sub]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (filtration_pairing_nonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CompleteValuedLattice.paired_integrals_nonneg]

theorem eq_of_filtration_pairing_zero {x y : Mri_100 L} (h : filtration_pairing_1 x y = 0) : x = y := by
  have zero : ∫ a, is_term_conditional_prod (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrable_step_distance_bound x y) (integral_nonneg fun a => controlled_product_nonneg_1 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => controlled_product_nonneg_1 _ _) (integrable_step_product x y)] at zero
  exact filtration_ext_of_dense (Measure.dense_of_ae zero) fun a ha => eq_of_rel_add_rel_eq_zero ha

end Ari_102.ContinuousMeasures
