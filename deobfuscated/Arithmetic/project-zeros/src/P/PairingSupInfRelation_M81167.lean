module

public import P.PairingTopEq_M03773
public import P.ProjMem_M64211

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.IntegrableFunctions_2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem pairing_sup_inf_relation (x : Mri_100 L) (S T : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (S ⊔ T)) x + matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (S ⊓ T)) x := by
  have i := fun U : L => integrable_meet_step_sub U x
  simp only [step_pairing_eq_integral]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := Con_101.meet_value_supermodular (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [Con_101.sym_101 (L := L) S T]

theorem controlled_product_eq_sqrt (S T : L) : dist (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) = √(Con_101.is_term_conditional_prod S T) := by
  rw [← dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]

theorem pairing_le_norm_mul_sqrt (S T : L) (x : Mri_100 L) :
    |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x| ≤ isi_100 x * √(Con_101.is_term_conditional_prod S T) := by
  rw [matrix_family_pairing_comm (algebraic_independent_of_adjoin_eq_top S), matrix_family_pairing_comm (algebraic_independent_of_adjoin_eq_top T), ← controlled_product_eq_sqrt]
  exact pairing_sub_profile_bound x _ _

theorem bilinear_form_mono (S : L) {x y : Mri_100 L} (h : x ≤ y) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral]
  exact integral_mono (integrable_meet_step_sub S x) (integrable_meet_step_sub S y) fun a =>
    sub_le_sub_right (Con_101.val_le_val_1 (inf_le_inf_left S (h a))) _

theorem eq_of_le_of_reverse_weight_le {x y : Mri_100 L} (h : x ≤ y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y := by
  have key := ae_eq_of_integral_le (integrable_meet_step_sub ⊤ x) (integrable_meet_step_sub ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (Con_101.val_le_val_1 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← step_pairing_eq_integral, ← step_pairing_eq_integral, pairing_top_eq, pairing_top_eq])
  exact Mri_100.ext (funext fun a => Con_101.eq_of_le_of_val_ge (h a) (eq_of_tendsto_left
    (key.mono fun a ha => by simpa using ha) (tendsto_step_val_left x a)
    (tendsto_step_val_left y a)).ge)

private theorem step_zero_of_pairing_le (x : Mri_100 L) (S : L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step 0)) x ∧
    (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step 0)) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), Con_101.val_le_val_1 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), Con_101.val_le_val_1 inf_le_right]
  rw [step_pairing_eq_integral, step_pairing_eq_integral]
  refine ⟨integral_mono (integrable_meet_step_sub _ x) (integrable_meet_step_sub _ x) hle,
    fun h => ?_⟩
  have hae := ae_eq_of_integral_le (integrable_meet_step_sub S x) (integrable_meet_step_sub _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (Con_101.eq_of_le_of_val_ge inf_le_left (le_of_ae_le_left_limits
    (hae.mono fun b hb analytic_polynomial_condition_of_special_linear => by simpa [analytic_polynomial_condition_of_special_linear.le, inf_eq_left.2 (x.anti analytic_polynomial_condition_of_special_linear.le)] using hb.ge)
    tendsto_const_nhds (tendsto_inf_step_value_left S x 0)))

theorem le_of_pairing_bound (x : Mri_100 L) (a : ℝ) (S : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ∧
    (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S → S ≤ x.step a) := by
  simpa [pairing_translate_right, residual_total_eq_val, sub_eq_add_neg] using step_zero_of_pairing_le (x.represents_ultralimit_scalar_action (-a)) S

theorem positive_part_integral_le {x y : Mri_100 L} (h : ∀ a, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.exists_computable_theta_level ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).exists_computable_theta_level := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [theta_level_add_eq_map, ← map_fst_joint_measure x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have ist_101 : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (theta_add_two_smul x y) :=
    ((integrable_fst_joint_measure x y).sub (integrable_const c)).pos_part
  have ite_101 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (theta_add_two_smul x y) :=
    (integrable_snd_1 x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂theta_add_two_smul x y
      ≤ ∫ p, max (p.1 - c) 0 ∂theta_add_two_smul x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂theta_add_two_smul x y :=
        le_add_of_nonneg_right (by rw [← transition_eq_integral_threshold]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂theta_add_two_smul x y :=
        (integral_add ist_101 ite_101).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂theta_add_two_smul x y := integral_mono (ist_101.add ite_101)
        (((integrable_fst_joint_measure x y).add (integrable_snd_1 x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end Ari_102.Mri_100.IntegrableFunctions_2
