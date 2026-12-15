module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimePeriodSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

theorem exists_parameter_lambda_ge (M : ℝ) : ∃ ω : indexed_polynomial_family_parameter_condition, M ≤ ω.Λ := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (max 7 ⌈Real.exp M⌉₊)
  have h7 : 7 ≤ p := le_trans (le_max_left _ _) hp
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp M ≤ p :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpos : 0 < Real.log p := Real.log_pos hp1
  classical
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨indexed_polynomial_family_parameter_condition.mk {P} (fun Q => if Q = P then 1 else 0) (Real.log p) hpos ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ]
    exact h7
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    rw [hQ, if_pos rfl]
    show (1 : ℝ) ≤ Real.log (p : ℝ) / Real.log (p : ℝ)
    rw [div_self hpos.ne']
  · show M ≤ Real.log (p : ℝ)
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log p := Real.log_le_log (Real.exp_pos M) parabolic_lie_automorphism_exp_of_nilpotent_ad

theorem auxiliary_scale_power_bounds {a G K r : ℝ} (ha : 10 ^ 5 ≤ a) (hG : a ^ 1000 ≤ G) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (h_le_8202 : r ≤ K) (h_le_8262 : K ≤ a) :
    a ^ 10 * G + 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) + r + 2 ≤ 2 * a ^ 10 * G ∧
    a ^ 10 * G ^ 2 + (r + 2) * (2 * a ^ 10 * G) ^ 6 * Real.log ((2 * a ^ 10 * G) ^ 9) ≤
      (2 * a ^ 10 * G) ^ 9 / 10 ^ 9 := by
  have harnack_imaginary_part : 1 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := lt_of_lt_of_le one_pos harnack_imaginary_part
  have continuous_matrix_eq : 1 ≤ G := le_trans (one_le_pow₀ harnack_imaginary_part) hG
  have hne_106 : 0 < G := lt_of_lt_of_le one_pos continuous_matrix_eq
  have hlo_156 : 1 ≤ a ^ 10 := one_le_pow₀ harnack_imaginary_part
  constructor
  · have exh_100 : Real.log (a / (a ^ 10)⁻¹) ≤ 11 * a := by
      rw [div_inv_eq_mul, ← pow_succ', Real.log_pow]
      have := Real.log_le_sub_one_of_pos ha0
      push_cast
      nlinarith
    have hle_124 : 0 ≤ Real.log (a / (a ^ 10)⁻¹) := by
      apply Real.log_nonneg
      rw [div_inv_eq_mul, ← pow_succ']
      exact one_le_pow₀ harnack_imaginary_part
    have h1 : 20 * (K + 1) * a * (1 + Real.log (a / (a ^ 10)⁻¹)) ≤ 20 * (2 * a) * a * (12 * a) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ ha0.le
      linarith
    have h7 : 10 ^ 5 ≤ a ^ 7 := le_trans ha (le_self_pow₀ harnack_imaginary_part (by norm_num))
    have h3 : 1 ≤ a ^ 3 := one_le_pow₀ harnack_imaginary_part
    have h_le_6662 : a ^ 10 = a ^ 7 * a ^ 3 := by ring
    have h4 : 482 * a ^ 3 ≤ a ^ 10 := by rw [h_le_6662]; nlinarith
    have h5 : a ≤ a ^ 3 := le_self_pow₀ harnack_imaginary_part (by norm_num)
    have abv_100 : 480 * a ^ 3 + a + 2 ≤ a ^ 10 := by nlinarith
    have h_loc_9582 : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) continuous_matrix_eq
    nlinarith
  · set S₁ := 2 * a ^ 10 * G with hS₁
    have hS1 : 10 ^ 10 ≤ S₁ := by
      have : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
        calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
          _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) ha 10
      have : a ^ 10 ≤ S₁ := by rw [hS₁]; nlinarith
      linarith [show (10 : ℝ) ^ 10 ≤ 10 ^ 50 by norm_num]
    have hS0 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS1
    have analytic_condition_12 : 1 ≤ S₁ := le_trans (by norm_num) hS1
    have hD : a ^ 10 * G ^ 2 ≤ S₁ ^ 2 := by
      rw [hS₁]
      have : a ^ 10 ≤ a ^ 20 := pow_le_pow_right₀ harnack_imaginary_part (by norm_num)
      nlinarith [sq_nonneg G, mul_pos hne_106 hne_106]
    have rea_104 : r + 2 ≤ S₁ := by
      have : a + 2 ≤ 3 * a := by linarith
      have : 3 * a ≤ S₁ := by
        rw [hS₁]
        have h_loc_102 : 2 ≤ a ^ 9 := le_trans (by norm_num) (le_trans ha (le_self_pow₀ harnack_imaginary_part (by norm_num)))
        have h_loc_3669 : a ^ 10 = a * a ^ 9 := by ring
        have h_loc_13632 : 2 * a ≤ a ^ 10 := by rw [h_loc_3669]; nlinarith
        have : a ^ 10 ≤ a ^ 10 * G := le_mul_of_one_le_right (by positivity) continuous_matrix_eq
        nlinarith
      linarith
    have hlg : Real.log (S₁ ^ 9) ≤ 9 * S₁ := by
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos hS0
      push_cast
      linarith
    have h_loc_8549 : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ analytic_condition_12)
    have hmid : (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ * S₁ ^ 6 * (9 * S₁) := by
      apply mul_le_mul _ hlg h_loc_8549 (by positivity)
      exact mul_le_mul_of_nonneg_right rea_104 (by positivity)
    have hsq : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ analytic_condition_12 (by norm_num)
    have h_loc_102 : S₁ ^ 9 = S₁ * S₁ ^ 8 := by ring
    have hfin : 10 * S₁ ^ 8 ≤ S₁ ^ 9 / 10 ^ 9 := by
      rw [h_loc_102, le_div_iff₀ (by norm_num)]
      have : 0 ≤ S₁ ^ 8 := by positivity
      nlinarith
    have : S₁ * S₁ ^ 6 * (9 * S₁) = 9 * S₁ ^ 8 := by ring
    linarith

theorem le_add_three_mul_of_sq {d e m ε : ℝ} (has_matrix_derivative_at_ratio : 0 ≤ d) (he0 : 0 ≤ e) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε)
    (hd : d ≤ Real.sqrt 2 * m + 4 * ε) (he : e ^ 2 ≤ d ^ 2 / 2) : e ≤ m + 3 * ε := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hsq : d ^ 2 ≤ (Real.sqrt 2 * m + 4 * ε) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have hx2 : (Real.sqrt 2 * m + 4 * ε) ^ 2 = 2 * m ^ 2 + 8 * Real.sqrt 2 * (m * ε) + 16 * ε ^ 2 := by
    rw [add_sq, mul_pow, hs]
    ring
  have hk : Real.sqrt 2 * (m * ε) ≤ 3 / 2 * (m * ε) := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hm0 hε0)
  have intertwine_transformed_operator : e ^ 2 ≤ (m + 3 * ε) ^ 2 := by nlinarith
  nlinarith

theorem exp_decay_absorbs_growth {L ε m s e₅ : ℝ} (trace_nondegenerate : 5000 ≤ L) (h_loc_4200 : ε = Real.exp (L * (-(1 / 27))))
    (h_le_2983 : e₅ = Real.exp (L * (-(1 / 243)))) (hm0 : 0 ≤ m) (hs0 : 0 ≤ s)
    (hm : m ≤ Real.exp (L * (1 / 200))) (hs : s ≤ Real.exp (L * (1 / 200))) :
    20 * ε * (m + s + 1) ≤ e₅ ^ 2 := by
  have hB1 : 1 ≤ Real.exp (L * (1 / 200)) := Real.one_le_exp (by linarith)
  have hε0 : 0 ≤ ε := by rw [h_loc_4200]; exact (Real.exp_pos _).le
  have h1 : 20 * ε * (m + s + 1) ≤ 60 * (ε * Real.exp (L * (1 / 200))) := by nlinarith
  have h2 : ε * Real.exp (L * (1 / 200)) = Real.exp (L * (-(1 / 27)) + L * (1 / 200)) := by
    rw [h_loc_4200, ← Real.exp_add]
  have h3 : e₅ ^ 2 = Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    rw [h_le_2983, sq, Real.exp_add]
  have h_le_2297 : (60 : ℝ) ≤ Real.exp 59 := by linarith [Real.add_one_le_exp (59 : ℝ)]
  have h4 : 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) ≤
      Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := by
    calc 60 * Real.exp (L * (-(1 / 27)) + L * (1 / 200))
        ≤ Real.exp 59 * Real.exp (L * (-(1 / 27)) + L * (1 / 200)) :=
          mul_le_mul_of_nonneg_right h_le_2297 (Real.exp_pos _).le
      _ = Real.exp (59 + (L * (-(1 / 27)) + L * (1 / 200))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L * (-(1 / 243)) + L * (-(1 / 243))) := Real.exp_le_exp.2 (by linarith)
  rw [h3]
  rw [h2] at h1
  linarith

theorem le_of_sq_le_sq_nonneg_1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

theorem fifth_error_exp_bounds {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    5000 ≤ Real.log sc.T ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) ∧
      prime_power_residue_family_condition.neg_mul_error_bound sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) ∧
      sc.T ^ (1 / 200 : ℝ) = Real.exp (Real.log sc.T * (1 / 200)) ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ 1 / 2 := by
  have continuous_matrix_eq_2 : (10 : ℝ) ^ 5000 ≤ sc.T := aev_102.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) continuous_matrix_eq_2
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x : ℝ, sc.T ^ x = Real.exp (Real.log sc.T * x) := fun x => Real.rpow_def_of_pos adj_101 x
  have trace_nondegenerate : 5000 ≤ Real.log sc.T := by
    have hlo_156 : (1 : ℝ) ≤ Real.log 10 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 10 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h := Real.log_le_log (by positivity) continuous_matrix_eq_2
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_loc_4200 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 3)) = _
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    norm_num
  have h_le_2983 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = Real.exp (Real.log sc.T * (-(1 / 243))) := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    norm_num
  refine ⟨trace_nondegenerate, h_loc_4200, h_le_2983, parabolic_lie_automorphism_exp_of_nilpotent_ad _, ?_⟩
  rw [h_loc_4200]
  have h1 : Real.exp (Real.log sc.T * (-(1 / 27))) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_neg_one_lt_d9]

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimePeriodSums
