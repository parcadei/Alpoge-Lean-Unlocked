import P.ModelLiftingPrinciples_M73727

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
open DenseRationalPlaceSystem

namespace root_nonvanishing_and_norm_separation

theorem unit_parametrization_coeff_double (e : ℕ) (he : 0 < e) (t : ℂ) : (exists_nonzero_unit_weight_parametrization e t).coeff (2 * e) = -(t / 2 + 1 / (2 * t)) := by
  have h1 : (X * (X ^ 2 - 1) ^ e : ℂ[X]).coeff (2 * e) = 0 := by
    have h : ((X ^ 2 - 1) ^ e : ℂ[X]) = expand ℂ 2 ((X - 1) ^ e) := by simp
    rw [show 2 * e = 2 * e - 1 + 1 by omega, coeff_X_mul, h, coeff_expand two_pos, ite_eq_right (by omega)]
  have h2 : ∀ c : ℂ, ((X + C c) ^ (2 * e)).coeff (2 * e) = 1 := fun c => by simp [coeff_X_add_C_pow]
  have h3 := h2 1
  have h4 := h2 (-1)
  rw [C_neg, ← sub_eq_add_neg, C_1] at h4
  rw [C_1] at h3
  rw [exists_nonzero_unit_weight_parametrization, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, h1, h3, h4]
  ring

theorem unit_parametrization_eval_zero (e : ℕ) (t : ℂ) : (exists_nonzero_unit_weight_parametrization e t).eval 0 = -(t / 2 + 1 / (2 * t)) := by
  simp only [exists_nonzero_unit_weight_parametrization, eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, pow_mul]
  ring

theorem infinite_place_power_estimate_1 {t : ℝ} (ht : 1 ≤ t) :
    t / 2 ≤ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ∧ ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ ≤ t := by
  have h : (t : ℂ) / 2 + 1 / (2 * t) = (t / 2 + 1 / (2 * t) : ℝ) := by push_cast; rfl
  have h1 : 1 / (2 * t) ≤ t / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 : 0 ≤ 1 / (2 * t) := by positivity
  rw [norm_neg, h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  constructor <;> linarith

end root_nonvanishing_and_norm_separation

theorem number_field_integrality_principle : root_nonvanishing_and_norm_separation := by
  intro e he
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ((2 * e + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : 1 ≤ d := by rw [hd]; exact_mod_cast Nat.le_add_left 1 _
  refine ⟨16 * d ^ 2, by nlinarith, fun t w ht hw => ?_⟩
  have mem_base_of_mem_dvr_localizations : 4 * d ≤ t := by nlinarith
  obtain ⟨hei_109, height_linear_forms_le⟩ := root_nonvanishing_and_norm_separation.infinite_place_power_estimate_1 (t := t) (by linarith)
  have hsum : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ‖∑ i, w i‖ := by
    have := prod_X_sub_C_coeff_card_pred Finset.univ w (by simp)
    rw [← hw, Finset.card_fin, Nat.add_sub_cancel, root_nonvanishing_and_norm_separation.unit_parametrization_coeff_double e he] at this
    rw [this, norm_neg]
  have height_bound_prod : ‖-((t : ℂ) / 2 + 1 / (2 * t))‖ = ∏ i, ‖w i‖ := by
    rw [← root_nonvanishing_and_norm_separation.unit_parametrization_eval_zero e, hw, eval_prod, norm_prod]
    simp
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) Finset.univ_nonempty
  have hM : t / 2 ≤ d * ‖w i‖ := by
    refine (hei_109.trans (hsum ▸ norm_sum_le _ _)).trans ((Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_)
    rw [Finset.card_fin, nsmul_eq_mul, hd]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [height_bound_prod, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])] at hei_109
    linarith
  by_contra! hcon
  have hti : t ≤ 16 * d ^ 2 * ‖w i‖ := by nlinarith [norm_nonneg (w i)]
  have hN : 4 * d ≤ ‖w i‖ / 2 := by
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < d)
    nlinarith
  have h1 : (‖w i‖ / 2) ^ (2 * e + 1) ≤ t := by
    rw [← Fin.prod_const]
    exact (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by linarith [hcon i j hti]).trans (height_bound_prod ▸ height_linear_forms_le)
  have h2 : (‖w i‖ / 2) ^ 3 ≤ t := (pow_le_pow_right₀ (by linarith) (by omega)).trans h1
  have h3 : 4 * d * (4 * d) * (‖w i‖ / 2) ≤ (‖w i‖ / 2) ^ 3 := by
    rw [pow_succ, sq]
    gcongr
  nlinarith

end w_arith.PolynomialLinearAlgebra_1.weighted_order_bound
