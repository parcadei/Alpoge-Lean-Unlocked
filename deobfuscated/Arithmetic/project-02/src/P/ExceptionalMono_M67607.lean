import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.PolynomialRelationCondition_M15334

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem
open NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 DenseRationalPlaceSystem

namespace number_field_log_bound_holds

theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} (h : e ≤ e') {t : σ → F}
    (hx : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, h0, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, h0, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, h3⟩

theorem four_mul_add_three_le_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 4 * b + 3 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((four_mul_add_three_le_window hG _).trans' (by omega))

theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (le_iterate_of_growth hG k b)

theorem one_le_product_of_linear_bound (g s : ℕ) (hs : 4 * g + 3 ≤ s) :
    1 ≤ (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) := by
  have hs' : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have ha : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have e : (1 + 1 / ((g : ℝ) + 1)) * (1 - 2 / ((s : ℝ) + 1)) =
      (((g : ℝ) + 2) * ((s : ℝ) - 1)) / (((g : ℝ) + 1) * ((s : ℝ) + 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hg0 : (0 : ℝ) ≤ g := by positivity
  nlinarith

end number_field_log_bound_holds

theorem number_field_log_bound_holds : four_term_bounds_of_polynomial_relation := by
  intro sums_1 norm G G₁ G' hG hlift hdesc scaled_root_bound g d con_105 F _ _ y hy
  have hr0 : 0 < finrank ℚ F := Module.finrank_pos
  have hr : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast hr0
  have h_loc_24420 : (0 : ℝ) < (finrank ℚ F : ℝ) := by linarith
  have hL : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hP : 0 ≤ finite_place_set_weight (exceptional_places y) := (sums_1.1 F (exceptional_places y) (exceptional_places y)).1
  have ht : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := by
    have := Real.log_nonneg hr
    linarith
  have hε : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  have congruent_one_pow : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hB0 : (0 : ℝ) ≤ (G' g : ℝ) := by positivity
  have wed_100 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) :=
    Real.one_le_rpow ht hB0
  have hA : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) :=
    div_nonneg hL h_loc_24420.le
  rcases norm F d y hy with h0 | ⟨d', y', rfl, hy', h_loc_23187, h_loc_21736, nonvanishing_on_closed_ball_of_frequently, hdiff⟩
  · rw [h0, zero_div]
    refine add_nonneg (mul_nonneg (by linarith) (div_nonneg hP h_loc_24420.le)) (mul_nonneg hB0 ?_)
    linarith
  obtain ⟨s, X, hs, hsG, extended_function_family, hspec, h_loc_16384⟩ := hdesc (4 * g + 3) d' F y' (by omega) hy' h_loc_23187 h_loc_21736
  have h_le_3485 : G s ≤ G^[9] s := number_field_log_bound_holds.iterate_mono_of_prime_power_window hG (i := 1) (by norm_num) s
  rcases scaled_root_bound s d' X extended_function_family F y' hy' hspec with hE | hineq
  · exact absurd (number_field_log_bound_holds.exceptional_mono_1 h_le_3485 hE) h_loc_16384
  simp only [] at hineq
  rw [nonvanishing_on_closed_ball_of_frequently] at hineq
  have hG₁ := hlift.1
  have log_height_nat_cast_le_finrank_mul : 2 * G s + 1 ≤ G' g := by
    have a1 : G s ≤ G₁ (4 * g + 3) := h_le_3485.trans hsG
    have a2 : G₁ (4 * g + 3) ≤ G₁ (G₁ g) :=
      hG₁.1 (number_field_log_bound_holds.four_mul_add_three_le_window hG₁ g)
    have a3 : 2 * G₁ (G₁ g) + 1 ≤ G₁ (G₁ (G₁ g)) := by
      have := number_field_log_bound_holds.four_mul_add_three_le_window hG₁ (G₁ (G₁ g))
      omega
    have le_one_sub_inv_mul : G₁^[3] g ≤ G₁^[99] g := number_field_log_bound_holds.iterate_mono_of_prime_power_window hG₁ (by norm_num) g
    have iterate_two_pow_le_ack := hlift.2 g
    have iterate_ack_le_higher_ack : G₁^[3] g = G₁ (G₁ (G₁ g)) := rfl
    omega
  have h_loc_14127 : 2 * (G s : ℝ) + 1 ≤ (G' g : ℝ) := by exact_mod_cast log_height_nat_cast_le_finrank_mul
  have h_loc_6145 : (0 : ℝ) ≤ (G s : ℝ) := by positivity
  have hu1 : (1 : ℝ) ≤ (1 + Real.log (finrank ℚ F)) ^ (G s) := one_le_pow₀ ht
  have huv : (1 + Real.log (finrank ℚ F)) ^ (G s) ≤
      (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have log_height_linear_family : 0 ≤ logHeight y' / (finrank ℚ F : ℝ) := div_nonneg (logHeight_nonneg y') h_loc_24420.le
  have hlo_102 := number_field_log_bound_holds.one_le_product_of_linear_bound g s hs
  have hc0 : 0 ≤ 1 - 2 / ((s : ℝ) + 1) := by
    have : (4 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
    rw [sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g := by positivity
    linarith
  have hd : vector_height y / (finrank ℚ F : ℝ) ≤ logHeight y' / (finrank ℚ F : ℝ) + 1 := by
    rw [div_add_one h_loc_24420.ne', div_le_div_iff_of_pos_right h_loc_24420]
    exact hdiff
  set h := logHeight y' / (finrank ℚ F : ℝ)
  set Q := finite_place_set_weight (exceptional_places y) / (finrank ℚ F : ℝ)
  set A := Real.log |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ)
  set u := (1 + Real.log (finrank ℚ F)) ^ (G s)
  set v := (1 + Real.log (finrank ℚ F)) ^ (G' g : ℝ)
  set ε := 1 / ((g : ℝ) + 1)
  set c := 1 - 2 / ((s : ℝ) + 1)
  have hQ : 0 ≤ Q := div_nonneg hP h_loc_24420.le
  have h_loc_1940 : 0 ≤ (G s : ℝ) * (A + u) := mul_nonneg h_loc_6145 (by linarith)
  have h1 : h ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) := by
    calc h ≤ h * ((1 + ε) * c) := le_mul_of_one_le_right log_height_linear_family hlo_102
      _ = (1 + ε) * (c * h) := by ring
      _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) :=
          mul_le_mul_of_nonneg_left hineq (by linarith)
  have h2 : (1 + ε) * ((G s : ℝ) * (A + u)) + 1 ≤ (G' g : ℝ) * (A + v) := by
    have evr_100 : (1 + ε) * ((G s : ℝ) * (A + u)) ≤ 2 * ((G s : ℝ) * (A + v)) := by
      apply mul_le_mul (by linarith) _ h_loc_1940 (by norm_num)
      exact mul_le_mul_of_nonneg_left (by linarith) h_loc_6145
    have blm_100 : (2 * (G s : ℝ) + 1) * (A + v) ≤ (G' g : ℝ) * (A + v) :=
      mul_le_mul_of_nonneg_right h_loc_14127 (by linarith)
    nlinarith
  calc vector_height y / (finrank ℚ F : ℝ) ≤ h + 1 := hd
    _ ≤ (1 + ε) * (Q + (G s : ℝ) * (A + u)) + 1 := by linarith
    _ = (1 + ε) * Q + ((1 + ε) * ((G s : ℝ) * (A + u)) + 1) := by ring
    _ ≤ (1 + ε) * Q + (G' g : ℝ) * (A + v) := by linarith

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
