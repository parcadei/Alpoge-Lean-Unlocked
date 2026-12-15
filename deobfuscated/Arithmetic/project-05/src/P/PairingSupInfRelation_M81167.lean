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
  have int := fun U => integrable_meet_step_sub U x
  simp only [step_pairing_eq_integral]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine integral_mono ((int _).add (int _)) ((int _).add (int _)) fun a => ?_
  have h₁ := Con_101.meet_value_supermodular (x.step a) S T
  have h₂ := Con_101.sym_101 S T
  simp only [inf_comm (x.step a)] at h₁
  dsimp only
  split_ifs <;> linarith

theorem controlled_product_eq_sqrt (S T : L) : dist (algebraic_independent_of_adjoin_eq_top S) (algebraic_independent_of_adjoin_eq_top T) = √(Con_101.is_term_conditional_prod S T) := by
  rw [← dist_sq_eq_controlled_product, Real.sqrt_sq dist_nonneg]

theorem pairing_le_norm_mul_sqrt (S T : L) (x : Mri_100 L) :
    |matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top T) x| ≤ isi_100 x * √(Con_101.is_term_conditional_prod S T) := by
  rw [matrix_family_pairing_comm _ x, matrix_family_pairing_comm _ x, ← controlled_product_eq_sqrt]
  exact pairing_sub_profile_bound x _ _

private theorem step_valuation_difference_mono (S : L) {x y : Mri_100 L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (val_mono (inf_le_inf_left S (h a))) _

theorem bilinear_form_mono (S : L) {x y : Mri_100 L} (h : x ≤ y) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) y := by
  rw [step_pairing_eq_integral, step_pairing_eq_integral]
  exact integral_mono (integrable_meet_step_sub S x) (integrable_meet_step_sub S y) (step_valuation_difference_mono S h)

theorem eq_of_le_of_reverse_weight_le {x y : Mri_100 L} (h : x ≤ y) (hm : y.mul_volume_ball_le_lintegral_of_circle_average ≤ x.mul_volume_ball_le_lintegral_of_circle_average) : x = y := by
  rw [← pairing_top_eq, ← pairing_top_eq, step_pairing_eq_integral, step_pairing_eq_integral] at hm
  have ae := ae_eq_of_integral_le (integrable_meet_step_sub ⊤ x) (integrable_meet_step_sub ⊤ y)
    (.of_forall (step_valuation_difference_mono ⊤ h)) hm
  refine filtration_ext_of_dense (Measure.dense_of_ae ae) fun a ha => Con_101.eq_of_le_of_val_ge (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem initial_step_lower_bound (x : Mri_100 L) (S : L) : matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step 0)) x ∧
    (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step 0)) x ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x → S ≤ x.step 0) := by
  have int := fun U => integrable_meet_step_sub U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (val_mono inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (val_mono inf_le_right) _
  simp only [step_pairing_eq_integral]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := ae_eq_of_integral_le (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (Con_101.le_of_rel_nonpos (by rw [Con_101.rel]; linarith)).trans (x.anti hbc.le)

theorem le_of_pairing_bound (x : Mri_100 L) (a : ℝ) (S : L) :
    matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ∧
    (matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) x - a * val (x.step a) ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top S) x - a * val S → S ≤ x.step a) := by
  simpa only [pairing_translate_right, residual_total_eq_val, shift_step, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    initial_step_lower_bound (x.represents_ultralimit_scalar_action (-a)) S

theorem positive_part_integral_le {x y : Mri_100 L} (h : ∀ a, 0 ≤ matrix_family_bilinear_form (algebraic_independent_of_adjoin_eq_top (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.exists_computable_theta_level ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).exists_computable_theta_level := by
  have bounded_integral_filtration : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (theta_add_two_smul x y) :=
    ((integrable_fst_joint_measure x y).sub (integrable_const c)).pos_part
  have h_loc_20870 : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (theta_add_two_smul x y) :=
    ((integrable_snd_1 x y).indicator (measurableSet_le (f := fun _ => c) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  have bounded_integral_filtration_at_three : Integrable (fun p : ℝ × ℝ => max (p.1 + p.2 - c) 0) (theta_add_two_smul x y) :=
    (((integrable_fst_joint_measure x y).add (integrable_snd_1 x y)).sub (integrable_const c)).pos_part
  rw [theta_level_add_eq_map, ← map_fst_joint_measure x y, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  refine (le_add_of_nonneg_right (h c)).trans ?_
  rw [transition_eq_integral_threshold, ← integral_add bounded_integral_filtration h_loc_20870]
  refine integral_mono (bounded_integral_filtration.add h_loc_20870) bounded_integral_filtration_at_three fun p => ?_
  dsimp only
  split_ifs with hp
  · rw [max_eq_left (sub_nonneg.2 hp)]
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_right (sub_nonpos.2 (not_le.1 hp).le), add_zero]
    exact le_max_right _ _

end Ari_102.Mri_100.IntegrableFunctions_2
