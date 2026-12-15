module

public import P.CeilIntervalBounds_M49566

@[expose] public section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.LogExp_1

theorem log_and_pow_le_of_threshold {h T : ℝ} (hh : 1 ≤ h) (hT : 100 ≤ T) : 1 ≤ Real.log (h * T) := by
  rw [Real.le_log_iff_exp_le (mul_pos (by linarith) (by linarith))]
  have := Real.exp_one_lt_d9
  nlinarith

theorem sqrt_error_le_neg_rpow {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1 / 10000) : Real.sqrt η ≤ 1 / 100 ∧ η ≤ Real.sqrt η := by
  have hs : Real.sqrt η ≤ 1 / 100 := by
    calc Real.sqrt η ≤ Real.sqrt ((1 / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 100 := Real.sqrt_sq (by norm_num)
  refine ⟨hs, ?_⟩
  have := Real.mul_self_sqrt h0.le
  have := Real.sqrt_nonneg η
  nlinarith

theorem mul_error_le_inv_four_hundred {ε s n q C : ℝ} (hε0 : 0 ≤ ε) (hs : 0 ≤ s) (hn : 1 ≤ n) (hq : 20 * n ≤ q) (hC : C ≤ n)
    (h : (ε + s) * n * q ^ 2 ≤ n ^ 2) : C * ε ≤ 1 / 400 := by
  have form_nonneg_of_mem : 0 ≤ n := by linarith
  have bracket_quadratic_form_le : ε * n * q ^ 2 ≤ n ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) form_nonneg_of_mem) (sq_nonneg _)) h
  have definable_formula_exists_arrays : ε * n * (20 * n) ^ 2 ≤ ε * n * q ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hq 2) (mul_nonneg hε0 form_nonneg_of_mem)
  have eva_104 : ε * (400 * n) * n ^ 2 ≤ 1 * n ^ 2 := by nlinarith
  have definable_exists_finite_coefficient_data : ε * (400 * n) ≤ 1 := le_of_mul_le_mul_right eva_104 (pow_pos (by linarith) 2)
  nlinarith [mul_le_mul_of_nonneg_right hC hε0]

theorem le_mul_of_difference_bound {lo C n a q q₁ L : ℝ} (h_lt_325 : 0 < L) (coefficient_norm_4 : L ≤ 1) (h_le_1542 : 0 ≤ C * n) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hdiff : q - q₁ ≤ C * n) (hlo : lo + (C + 20) * n + 4 * a ≤ q * L) : lo ≤ (q₁ - 3 * a - 8 * n) * L := by
  have h1 : (q - C * n) * L ≤ q₁ * L := mul_le_mul_of_nonneg_right (by linarith) h_lt_325.le
  have h2 : (3 * a + 8 * n) * L ≤ 3 * a + 8 * n := mul_le_of_le_one_right (by linarith) coefficient_norm_4
  have h3 : C * n * L ≤ C * n := mul_le_of_le_one_right h_le_1542 coefficient_norm_4
  nlinarith

theorem log_estimate_of_parameter_bounds {S D C h W ρ X Θ : ℝ} (hΘ : 100 ≤ Θ) (hS0 : 0 ≤ S) (hS : S ≤ 2 * Θ) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) (analytic_geometry : 0 ≤ C) (h_loc_16224 : C ≤ Θ) (hh : 0 ≤ h) (h_ne_zero_699 : 0 ≤ W) (hW : W ≤ Θ) (h_lt_505 : 0 ≤ ρ)
    (hρ : ρ ≤ 2 * Θ) (h_loc_24386 : 0 ≤ X) (hX : X ≤ 2 * Θ) :
    0 ≤ S * D + C * h * W * ρ * X ∧ S * D + C * h * W * ρ * X + h ≤ h * Θ ^ 6 := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have t1 : S * D ≤ 2 * Θ * (h * Θ) := mul_le_mul hS hD hD0 (by linarith)
  have p1 : 0 ≤ C * h := mul_nonneg analytic_geometry hh
  have p2 : 0 ≤ C * h * W := mul_nonneg p1 h_ne_zero_699
  have projection_eq_of_bracket_eq_zero : 0 ≤ C * h * W * ρ := mul_nonneg p2 h_lt_505
  have t2 : C * h * W * ρ * X ≤ Θ * h * Θ * (2 * Θ) * (2 * Θ) := by
    have a1 := mul_le_mul_of_nonneg_right h_loc_16224 hh
    have a2 := mul_le_mul a1 hW h_ne_zero_699 (mul_nonneg h_le_3767 hh)
    have a3 := mul_le_mul a2 hρ h_lt_505 (mul_nonneg (mul_nonneg h_le_3767 hh) h_le_3767)
    exact mul_le_mul a3 hX h_loc_24386 (mul_nonneg (mul_nonneg (mul_nonneg h_le_3767 hh) h_le_3767) (by linarith))
  refine ⟨add_nonneg (mul_nonneg hS0 hD0) (mul_nonneg projection_eq_of_bracket_eq_zero h_loc_24386), ?_⟩
  have h_le_1350 : 10000 ≤ Θ ^ 2 := by nlinarith
  have h_le_4227 : 0 ≤ h * Θ ^ 4 := mul_nonneg hh (by positivity)
  have shifted_commutator_sandwich_eq_zero : h * Θ ^ 4 * 10000 ≤ h * Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_left h_le_1350 h_le_4227
  have mul_106 : h * 1 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hh
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : h * Θ ^ 2 ≤ h * Θ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hh
  nlinarith

theorem polynomial_error_bound {N D Y C h W n ε E Θ : ℝ} (hΘ : 100 ≤ Θ) (lie_103 : 0 ≤ N) (hN : N ≤ Θ ^ 451)
    (hD : D ≤ h * Θ ^ 6) (hY : 0 ≤ Y) (analytic_geometry : 0 ≤ C) (hC : C ≤ Θ) (hh : 0 ≤ h) (h_ne_zero_699 : 0 ≤ W) (hW : W ≤ Θ)
    (form_nonneg_of_mem : 0 ≤ n) (hn : n ≤ Θ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (h_loc_1940 : 0 ≤ E) (hE : E ≤ Θ) :
    N * (D - Y) + C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ h * Θ ^ 700 := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have mul_vec_mem : 0 ≤ h * Θ ^ 6 := mul_nonneg hh (by positivity)
  have p1 : N * (D - Y) ≤ Θ ^ 451 * (h * Θ ^ 6) :=
    (mul_le_mul_of_nonneg_left (by linarith) lie_103).trans (mul_le_mul_of_nonneg_right hN mul_vec_mem)
  have a1 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ form_nonneg_of_mem hn 2
  have a2 : ε * n * E ^ 2 ≤ 1 * Θ * Θ ^ 2 :=
    mul_le_mul (mul_le_mul hε hn form_nonneg_of_mem zero_le_one) (pow_le_pow_left₀ h_loc_1940 hE 2) (sq_nonneg _) (by positivity)
  have a3 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have le_one_sub_inv_mul : n ^ 2 + ε * n * E ^ 2 ≤ 2 * Θ ^ 3 := by nlinarith
  have iterate_two_pow_le_ack : 0 ≤ n ^ 2 + ε * n * E ^ 2 := by positivity
  have p2 : C * h * W * N * (n ^ 2 + ε * n * E ^ 2) ≤ Θ * h * Θ * Θ ^ 451 * (2 * Θ ^ 3) := by
    have evr_100 := mul_le_mul_of_nonneg_right hC hh
    have blm_100 := mul_le_mul evr_100 hW h_ne_zero_699 (mul_nonneg h_le_3767 hh)
    have def_100 := mul_le_mul blm_100 hN lie_103 (mul_nonneg (mul_nonneg h_le_3767 hh) h_le_3767)
    exact mul_le_mul def_100 le_one_sub_inv_mul iterate_two_pow_le_ack (by positivity)
  have k : Θ ^ 457 + 2 * Θ ^ 456 ≤ Θ ^ 700 := by
    have e1 : Θ ^ 457 = Θ ^ 456 * Θ := pow_succ _ _
    have e2 : Θ ^ 458 = Θ ^ 456 * Θ ^ 2 := by ring
    have c1 : Θ ^ 456 * Θ + 2 * Θ ^ 456 ≤ Θ ^ 456 * Θ ^ 2 := by
      have : 0 ≤ Θ ^ 456 := by positivity
      have q : Θ + 2 ≤ Θ ^ 2 := by nlinarith
      calc Θ ^ 456 * Θ + 2 * Θ ^ 456 = Θ ^ 456 * (Θ + 2) := by ring
        _ ≤ Θ ^ 456 * Θ ^ 2 := mul_le_mul_of_nonneg_left q this
    have c2 : Θ ^ 458 ≤ Θ ^ 700 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    calc Θ ^ 457 + 2 * Θ ^ 456 = Θ ^ 456 * Θ + 2 * Θ ^ 456 := by rw [e1]
      _ ≤ Θ ^ 456 * Θ ^ 2 := c1
      _ = Θ ^ 458 := by ring
      _ ≤ Θ ^ 700 := c2
  have k' := mul_le_mul_of_nonneg_left k hh
  nlinarith

theorem scale_error_le_inv_sqrt {Θ T o s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_arg_9478 : Θ ^ 228 ≤ T ^ (3 / 20 : ℝ)) (h_le_1001 : 0 ≤ o)
    (ho : o ≤ T ^ (-(13 / 20 : ℝ))) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    Θ * o + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) ∧
    s * (Θ * o + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ))) + T ^ (-(9 / 10 : ℝ)) + T ^ (-(9 / 10 : ℝ)) ≤
      Θ ^ 300 * (o + T ^ (-(9 / 10 : ℝ))) := by
  have h_le_3767 : 0 ≤ Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have adj_101 : 0 < T := by linarith
  have key : ∀ x, x ≤ Θ ^ 227 * T ^ (-(13 / 20 : ℝ)) + 3 * Θ ^ 226 * T ^ (-(9 / 10 : ℝ)) →
      x ≤ T ^ (-(1 / 2 : ℝ)) := fun x hx => RealSequenceBounds_1.valuation_derivation_change_le hΘ hT h_arg_9478 hx
  have ha0 : 0 ≤ T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have analytic_polynomial_condition_of_special_linear : 0 ≤ T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
  generalize T ^ (-(13 / 20 : ℝ)) = a at *
  generalize T ^ (-(9 / 10 : ℝ)) = b at *
  have h_le_561 : Θ ≤ Θ ^ 227 := le_self_pow₀ h_le_5806 (by norm_num)
  have h_le_8480 : 1 ≤ Θ ^ 226 := one_le_pow₀ h_le_5806
  have h_loc_20553 : Θ ^ 227 = Θ ^ 226 * Θ := pow_succ _ _
  have h_loc_6292 : Θ * o ≤ Θ * a := mul_le_mul_of_nonneg_left ho h_le_3767
  have h_le_1707 : Θ * a ≤ Θ ^ 227 * a := mul_le_mul_of_nonneg_right h_le_561 ha0
  have hb : b ≤ Θ ^ 226 * b := by nlinarith
  have h2 : Θ * o + b + b ≤ Θ ^ 227 * a + 3 * Θ ^ 226 * b := by nlinarith
  have h3 : s * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * o + b + b) :=
    mul_le_mul_of_nonneg_right hs (by nlinarith)
  refine ⟨key _ (by linarith), key _ h2, key _ ?_, ?_⟩
  · have : Θ ^ 226 * (Θ * o + b + b) ≤ Θ ^ 226 * (Θ * a + b + b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : Θ ^ 226 * (Θ * a + b + b) = Θ ^ 227 * a + 2 * (Θ ^ 226 * b) := by rw [h_loc_20553]; ring
    nlinarith
  · have e : Θ ^ 226 * (Θ * o + b + b) = Θ ^ 227 * o + 2 * (Θ ^ 226 * b) := by rw [h_loc_20553]; ring
    have h_le_7898 : Θ ^ 227 ≤ Θ ^ 300 := pow_le_pow_right₀ h_le_5806 (by norm_num)
    have transpose_mul_form_eq_form_mul : 4 * Θ ^ 226 ≤ Θ ^ 227 := by rw [h_loc_20553]; nlinarith
    have bracket_quadratic_form_le : Θ ^ 227 * o ≤ Θ ^ 300 * o := mul_le_mul_of_nonneg_right h_le_7898 h_le_1001
    have definable_formula_exists_arrays : 4 * Θ ^ 226 * b ≤ Θ ^ 300 * b := mul_le_mul_of_nonneg_right (transpose_mul_form_eq_form_mul.trans h_le_7898) analytic_polynomial_condition_of_special_linear
    nlinarith

theorem dist_le_of_approx_minimizers {n δ δ₁ η s C : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁) (hs : 0 ≤ s) (hη : η ≤ s)
    (hC : 600 ≤ C) :
    Real.sqrt (30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η)) ≤ Real.sqrt (C * n * (δ + δ₁ + s)) := by
  apply Real.sqrt_le_sqrt
  have hX : 0 ≤ n * (δ + δ₁ + s) := mul_nonneg hn (by linarith)
  have shifted_commutator_sandwich_eq_zero : 30 * n * (2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η) ≤ 480 * (n * (δ + δ₁ + s)) := by
    have : 2 * (δ + s) + η + (2 * (8 * δ₁ + s) + η) + η ≤ 16 * (δ + δ₁ + s) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hn]
  have mul_106 : 480 * (n * (δ + δ₁ + s)) ≤ C * (n * (δ + δ₁ + s)) := mul_le_mul_of_nonneg_right (by linarith) hX
  calc _ ≤ 480 * (n * (δ + δ₁ + s)) := shifted_commutator_sandwich_eq_zero
    _ ≤ C * (n * (δ + δ₁ + s)) := mul_106
    _ = C * n * (δ + δ₁ + s) := by ring

theorem weighted_product_bound_2 {Θ T N s : ℝ} (hΘ : 100 ≤ Θ) (hT : 1 ≤ T) (h_arg_4300 : Θ ^ 460 ≤ T ^ (1 / 2000 : ℝ)) (lie_103 : 0 ≤ N)
    (hN : N ≤ Θ ^ 451) (hs0 : 0 ≤ s) (hs : s ≤ Θ ^ 226) :
    N ≤ T ^ (1 / 2000 : ℝ) ∧ (Θ ^ 18) ^ 13 * s ≤ Θ ^ 700 ∧ (Θ ^ 18) ^ 11 * N ≤ Θ ^ 700 ∧
      2 * N * T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  have h_le_5806 : 1 ≤ Θ := by linarith
  have adj_101 : 0 < T := by linarith
  have h_le_5923 : Θ ^ 451 ≤ Θ ^ 460 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  refine ⟨hN.trans (h_le_5923.trans h_arg_4300), ?_, ?_, ?_⟩
  · rw [← pow_mul]
    calc Θ ^ (18 * 13) * s ≤ Θ ^ (18 * 13) * Θ ^ 226 := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Θ ^ 460 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  · rw [← pow_mul]
    calc Θ ^ (18 * 11) * N ≤ Θ ^ (18 * 11) * Θ ^ 451 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = Θ ^ 649 := by rw [← pow_add]
      _ ≤ Θ ^ 700 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  · have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 2 : ℝ) * T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add adj_101]; norm_num
    have h_loc_14358 : Θ ^ 452 = Θ ^ 451 * Θ := pow_succ _ _
    have shifted_commutator_sandwich_eq_zero : 2 * N ≤ Θ ^ 452 := by
      have : 0 ≤ Θ ^ 451 := by positivity
      nlinarith
    have mul_106 : Θ ^ 452 ≤ T ^ (1 / 2000 : ℝ) := (pow_le_pow_right₀ h_le_5806 (by norm_num)).trans h_arg_4300
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [e]
    exact mul_le_mul_of_nonneg_right (shifted_commutator_sandwich_eq_zero.trans (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)) (inv_nonneg.mpr adj_101.le)

theorem two_thirds_power_comparison {U t Θ : ℝ} (hΘ : 100 ≤ Θ) (ht : Θ ^ 9 ≤ t) (dedekind_valuation : t / 8 ≤ U) (double_le_scaled_pow : U ≤ t / 4) :
    t / 32 ≤ U ∧ U ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ ∧ U - 3 * Θ ≤ t / 2 ∧ t / 32 ≤ U - 3 * Θ - Θ ^ 6 ∧
      U - 3 * Θ - Θ ^ 6 ≤ t / 2 ∧ U ≤ t := by
  have h_le_5806 : 1 ≤ Θ := by linarith
  have field_condition_of_matrix_valuation : Θ ^ 9 = Θ ^ 8 * Θ := pow_succ _ _
  have h_loc_9582 : 100 * Θ ^ 8 ≤ Θ ^ 9 := by
    rw [field_condition_of_matrix_valuation]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 8]
  have shifted_commutator_sandwich_eq_zero : Θ ≤ Θ ^ 8 := le_self_pow₀ h_le_5806 (by norm_num)
  have card_orthogonal_set_le : Θ ^ 6 ≤ Θ ^ 8 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have com_109 : 0 ≤ Θ ^ 6 := by positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem max_add_step_bound {D h T₁ Q C E n : ℝ} (hh : 0 ≤ h) (hT₁ : 0 ≤ T₁) (hQ : 1 ≤ Q) (hE : 0 ≤ E) (hn : 1 ≤ n)
    (hC : 0 ≤ C) (hle_105 : D + h ≤ T₁ + C * h * Q * (E + n ^ 2)) :
    max D 0 + h ≤ T₁ + (C + 600) * h * Q * (E + n ^ 2) := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have h_loc_379 : 1 ≤ Q * (E + n ^ 2) := by nlinarith
  have k : h ≤ h * (Q * (E + n ^ 2)) := by nlinarith
  have com_109 : 0 ≤ C * (h * (Q * (E + n ^ 2))) := mul_nonneg hC (by nlinarith)
  have e1 : C * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) := by ring
  have e2 : (C + 600) * h * Q * (E + n ^ 2) = C * (h * (Q * (E + n ^ 2))) + 600 * (h * (Q * (E + n ^ 2))) := by
    ring
  rcases le_total D 0 with hD | hD
  · rw [max_eq_right hD]; nlinarith
  · rw [max_eq_left hD]; nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.LogExp_1
