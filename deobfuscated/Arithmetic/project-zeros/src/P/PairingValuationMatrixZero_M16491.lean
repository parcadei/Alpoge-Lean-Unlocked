module

public import P.ZeroMemPolarCone_M19271
public import P.BilinearFormShiftBound_M81768

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.MeasureComparison

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone Had_100

variable (A : DenseRationalPlaceSystem) {Γ Δ Θ scale_eq_1 : Type}

private theorem pairing_valuation_matrix_zero {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) (hfix : bou_100 Z y) : matrix_family_bilinear_form y (witt_lift_matrix_condition A.toNormalizedMeasureAction Z') = 0 := by
  have lie_103 : mem_polar_cone_1 (0 : A.M.F) := fun p _ => by simp
  have h' := (polar_cone_of_indep h (mem_polar_cone_of_action_eq_zero hy) lie_103 (by rw [box_zero_eq_top]; exact mem_polar_cone_of_action_eq_zero hy) hfix (box_cone_and_is_closed_of_bounded_parameters Z).1.zero
    (box_cone_and_is_closed_of_bounded_parameters Z').1.zero (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) hZ')).2.1
  rw [box_zero_eq_top, zero_box_add_1, bilinear_form_zero_right, bilinear_form_zero_left, add_zero] at h'
  exact h'

theorem independent_extension_comparison {X₀ : characteristic_locus → Γ} {D : characteristic_locus → Δ} {B' : characteristic_locus → Θ} {B'' : characteristic_locus → scale_eq_1}
    (h_le_5730 : Loc X₀) (hD : Loc D) (hB' : Loc B') (h_le_8646 : Loc B'')
    (hi₁ : Indep (exi_114 X₀ D) B') (hi₂ : Indep X₀ (exi_114 B'' D))
    (hf₁ : observable_relation (exi_114 B'' X₀) (exi_114 B' X₀)) (hf₂ : observable_relation (exi_114 B' X₀) (exi_114 B'' X₀))
    {H₀ : ℝ} (h_loc_107 : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_6434 : mem_polar_cone_1 x) (hx : bou_100 (exi_114 X₀ D) x)
    (hf₀ : f.mul_volume_ball_le_lintegral_of_circle_average = 0) (hf : bou_100 (exi_114 B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (lie_bracket_eq_zero_of_ne : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤ e₁)
    (hfB : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ≤ e') :
    ∀ u : A.M.F, u.mul_volume_ball_le_lintegral_of_circle_average = 0 → bou_100 X₀ u →
      matrix_family_bilinear_form x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * isi_100 u := by
  intro u h_mem_1062 hu
  have h_le_2961 : 0 ≤ H₀ := le_trans (entropy_nonneg X₀) h_loc_107
  have h_le_4414 : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (exi_114 X₀ D) := ResidueSums.loc_map_two h_le_5730 hD Prod.mk
  have h_loc_14023 : Indep X₀ B' := Indep.mono hi₁ (observable_relation_prime_power_zero_one X₀ D) (random_variable_relation_refl B')
  have h_loc_837 : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (observable_relation_prime_power_zero_one B'' D) (random_variable_relation_refl X₀)
  have hB'X : Indep B' X₀ := Indep.symm h_loc_14023
  have h_loc_24595 : Indep (exi_114 (exi_114 X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h ⊢; tauto) (random_variable_relation_refl B')
  have lie_103 : mem_polar_cone_1 (0 : A.M.F) := fun p _ => by simp
  have hPN : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) := mem_polar_cone_of_local h_le_5730
  have h_loc_8577 : mem_polar_cone_1 (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := mem_polar_cone_of_local h_le_8646
  have h_loc_138 : bou_100 (exi_114 X₀ D) (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) := bou_100.mono (bounded_parameter_set_of_loc h_le_5730) (observable_relation_prime_power_zero_one X₀ D)
  have h_loc_5375 : bou_100 (exi_114 B'' D) (witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := bou_100.mono (bounded_parameter_set_of_loc h_le_8646) (observable_relation_prime_power_zero_one B'' D)
  have hfN : mem_polar_cone_1 f := mem_polar_cone_of_action_eq_zero hf₀
  have h_loc_3310 : mem_polar_cone_1 (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hf₀, h_loc_8577.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have h_loc_22293 : mem_polar_cone_1 (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) := mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, h_loc_6434.mul_volume_ball_le_lintegral_of_circle_average, hPN.mul_volume_ball_le_lintegral_of_circle_average, add_zero])
  have hfP : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) = 0 := pairing_valuation_matrix_zero A (Indep.symm hi₂) h_le_5730 hf₀ hf
  have h_lt_1145 : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' X₀) = witt_lift_matrix_condition A.toNormalizedMeasureAction B'' ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀ := by
    rw [valuation_matrix_eq_of_same_fibers (W := A.toNormalizedMeasureAction) hf₂ hf₁]; exact (independent_sum_and_orthogonality h_loc_837).1
  have hswap : witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 X₀ B') = witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 B' X₀) :=
    valuation_matrix_eq_of_same_fibers (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h ⊢; tauto)
  have h_loc_17832 := polar_cone_of_indep (Indep.symm hi₂) hfN h_loc_8577 h_loc_3310 hf h_loc_5375 (box_cone_and_is_closed_of_bounded_parameters X₀).1.zero
    (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) h_le_5730)
  have h_loc_7251 : matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction (exi_114 X₀ B')) ≤ e' := by
    rw [hswap, h_lt_1145]
    have h := h_loc_17832.2.1
    rw [box_zero_eq_top, bilinear_form_zero_left, add_zero] at h
    rw [h]; exact hfB
  have hei_109 : 0 ≤ matrix_family_bilinear_form f (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) + e' := by rw [hfP]; linarith
  have h_loc_19016 := polar_cone_parameter_bound A.toNormalizedMeasureAction h_le_5730 hB' hXD h_loc_14023 h_loc_24595 hf₀ h_loc_6434 hx hΛ lie_bracket_eq_zero_of_ne h_loc_107 hH₁
    ((dist_comm _ _).trans_le hd) h_loc_7251 hei_109
  have h_loc_24081 := polar_cone_of_indep hi₁ h_loc_6434 hPN h_loc_22293 hx h_loc_138 (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) hB') (box_cone_and_is_closed_of_bounded_parameters B').1.zero
  have h_loc_22316 : matrix_family_bilinear_form (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) = matrix_family_bilinear_form x (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) := by
    have h := h_loc_24081.2.1
    rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at h
    exact h
  have h_le_6114 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [local_value_sq_eq h_le_5730]; exact h_loc_107))
  have h_loc_5630 : matrix_family_bilinear_form (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B')
    have h2 : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) * dist (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul h_le_6114 ((dist_comm _ _).trans_le hd) dist_nonneg h_le_4414
    have c1 := matrix_family_pairing_comm (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
    have c2 := matrix_family_pairing_comm (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
    linarith
  have h_loc_20502 : f ⊞₂ (witt_lift_matrix_condition A.toNormalizedMeasureAction B'' ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) = (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀ := by
    have h := h_loc_17832.2.2
    rw [box_zero_eq_top, zero_box_add_1] at h
    exact h
  have h_le_8851 := FiniteMeasureAverage.bilinear_form_shift_bound A hB'X f
  rw [h_lt_1145, h_loc_20502, hfP] at h_le_8851
  have h_loc_12723 : dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h_loc_12723)
  have h_loc_17190 := polar_cone_of_indep (Indep.symm hi₂) h_loc_3310 lie_103 (by rw [box_zero_eq_top]; exact h_loc_3310)
    ((box_cone_and_is_closed_of_bounded_parameters (exi_114 B'' D)).1.box _ hf _ h_loc_5375) (box_cone_and_is_closed_of_bounded_parameters (exi_114 B'' D)).1.zero
    (bounded_parameter_set_of_loc (W := A.toNormalizedMeasureAction) h_le_5730) hu
  have hfu : matrix_family_bilinear_form ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) u = matrix_family_bilinear_form (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) u := by
    have h := h_loc_17190.2.1
    rw [zero_box_add_1, bilinear_form_zero_right, zero_add] at h
    exact h
  have h_loc_17460 : matrix_family_bilinear_form u (witt_lift_matrix_condition A.toNormalizedMeasureAction B') = 0 := pairing_valuation_matrix_zero A h_loc_14023 hB' h_mem_1062 hu
  have c1 := pairing_box_add_of_opposite u x (witt_lift_matrix_condition A.toNormalizedMeasureAction B')
  have c2 := pairing_box_add_of_opposite u (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
  have curve_point_vanishing_of_fiber_hypotheses := pairing_sub_le_dist_mul_norm u ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
  have h_loc_17425 : dist ((x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ≤ e₁ := by
    have h := dist_translate_scaled_sum (x ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) (f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
    rw [dist_self, add_zero] at h
    linarith
  have integer_ring_criterion_of_saturation := pairing_sub_le_dist_mul_norm u ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀)
  have h_loc_6260 := matrix_norm_nonneg u
  have curve_point_bound_of_auxiliary_bounds := mul_le_mul_of_nonneg_left h_loc_17425 h_loc_6260
  have valuation_extension_of_approximation := mul_le_mul_of_nonneg_left hdist h_loc_6260
  have polynomial_reduction_of_finite_count := matrix_family_pairing_comm x u
  have polynomial_criterion_of_valuation_bounds := matrix_family_pairing_comm ((f ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction B'') ⊞₂ witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) u
  have polynomial_elimination_of_local_criteria := matrix_family_pairing_comm (witt_lift_matrix_condition A.toNormalizedMeasureAction X₀) u
  rw [add_mul]
  linarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.MeasureComparison
