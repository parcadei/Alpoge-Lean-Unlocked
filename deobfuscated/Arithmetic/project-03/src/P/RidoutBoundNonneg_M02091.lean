module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1

private theorem ridout_bound_nonneg (n : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ ridout_bound n s := by
  unfold ridout_bound
  refine Finset.sum_nonneg fun i _ => ?_
  have : 0 ≤ 1 - s := by linarith
  positivity

private theorem ridout_parameter_estimate_1 (hC : binomial_majority_tail_scaling) {n d : ℕ} {κ η s e : ℝ} (hn : 1 ≤ n) (hκ : 2 ≤ κ)
    (hd : (d : ℝ) * ridout_bound n (1 / κ) ≤ 1) (he : 0 < e) (hη : 8 * (n : ℝ) / e ≤ η) (hlt_103 : 0 < η)
    (hs0 : 0 ≤ s) (hs1 : κ * s ≤ 1 - η) :
    (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * ridout_bound n s < 1 := by
  have h_loc_8506 : 0 < κ := by linarith
  have hinv : 1 / κ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hκ
  have h_loc_2861 : 0 ≤ 1 / κ := (one_div_pos.mpr h_loc_8506).le
  have hκs : 0 ≤ κ * s := mul_nonneg h_loc_8506.le hs0
  have hI0 : 0 ≤ ridout_bound n (1 / κ) := ridout_bound_nonneg n h_loc_2861 (by linarith)
  have hcvx : ridout_bound n ((κ * s) * (1 / κ)) ≤ (κ * s) * ridout_bound n (1 / κ) :=
    hC n (κ * s) (1 / κ) hn hκs (by linarith) h_loc_2861 hinv
  have hss : (κ * s) * (1 / κ) = s := by
    rw [mul_one_div]
    exact mul_div_cancel_left₀ s h_loc_8506.ne'
  rw [hss] at hcvx
  have h_loc_2131 : (d : ℝ) * ridout_bound n s ≤ 1 - η := by
    calc (d : ℝ) * ridout_bound n s ≤ d * ((κ * s) * ridout_bound n (1 / κ)) :=
          mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg d)
      _ = (κ * s) * (d * ridout_bound n (1 / κ)) := by ring
      _ ≤ (κ * s) * 1 := mul_le_mul_of_nonneg_left hd hκs
      _ ≤ 1 - η := by linarith
  have h_le_6528 : 0 < 4 / e := div_pos (by norm_num) he
  have h_ne_zero_1198 : 0 < (1 + 4 / e) ^ (2 * n - 1) := pow_pos (by linarith) _
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  have h_le_3671 : (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (8 * n / e) := by
    calc (1 + 4 / e) ^ (2 * n - 1) ≤ Real.exp (4 / e) ^ (2 * n - 1) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 / e)]) _
      _ = Real.exp (((2 * n - 1 : ℕ) : ℝ) * (4 / e)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (8 * n / e) := by
          apply Real.exp_le_exp.mpr
          calc ((2 * n - 1 : ℕ) : ℝ) * (4 / e) ≤ (2 * n) * (4 / e) :=
                mul_le_mul_of_nonneg_right h2n h_le_6528.le
            _ = 8 * n / e := by ring
  have hlt : 1 - η < Real.exp (-η) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hlt_103.ne')]
  calc (d : ℝ) * (1 + 4 / e) ^ (2 * n - 1) * ridout_bound n s
        = (1 + 4 / e) ^ (2 * n - 1) * (d * ridout_bound n s) := by ring
    _ ≤ (1 + 4 / e) ^ (2 * n - 1) * (1 - η) := mul_le_mul_of_nonneg_left h_loc_2131 h_ne_zero_1198.le
    _ < (1 + 4 / e) ^ (2 * n - 1) * Real.exp (-η) := mul_lt_mul_of_pos_left hlt h_ne_zero_1198
    _ ≤ Real.exp (8 * n / e) * Real.exp (-η) := mul_le_mul_of_nonneg_right h_le_3671 (Real.exp_pos _).le
    _ = Real.exp (8 * n / e + -η) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem ridout_polynomial_estimate : auxiliary_polynomial_condition_2 := by
  intro hC n d t hn hd κ hκ hβ
  obtain ⟨h_loc_17468, h_loc_24204⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with h_arg_7427
  set e : ℕ := polynomial_degree_bound_three_params n d t with he
  set K : ℕ := polynomial_complexity_bound_5 n d t with hK
  set h : ℕ := polynomial_degree_bound_of_dimension_and_order n d t with hh
  set r : ℕ := level_degree_growth_bound n d t with hr
  set k : ℕ := level_elimination_degree_bound n d t with hk
  have h_loc_12605 : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have h_loc_11550 : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have h_loc_19793 : h = polynomial_rank_bound (2 * (n - 1)) e + K + 4 * n := rfl
  have h_loc_11526 : polynomial_elimination_degree_bound n d t = 6 * h + e + 8 * (d + 2) := rfl
  have h_loc_14630 : r = 2 * n * (d + 1) * (t + 1) := rfl
  have h_loc_3770 : k = (r ^ 2 + 1) * (polynomial_elimination_degree_bound n d t + (d + 2 * degree_growth_bound_6 d t + 2) ^ 8 + 1) + 2 * r ^ 2 + 7 := rfl
  have h_le_8629 : (r ^ 2 + 1) * polynomial_elimination_degree_bound n d t ≤ k := by
    have := Nat.mul_le_mul_left (r ^ 2 + 1)
      (show polynomial_elimination_degree_bound n d t ≤ polynomial_elimination_degree_bound n d t + (d + 2 * degree_growth_bound_6 d t + 2) ^ 8 + 1 by omega)
    omega
  have h_le_582 : polynomial_elimination_degree_bound n d t ≤ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h_le_8629
  have rea_104 : 2 ≤ r := by
    rw [h_loc_14630]
    calc 2 = 2 * 1 * 1 * 1 := by norm_num
      _ ≤ 2 * n * (d + 1) * (t + 1) := by gcongr <;> omega
  have h_le_3127 : 64 * d ^ 2 ≤ e := by
    rw [h_loc_12605]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have h_le_77 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have h_le_346 : 4 ≤ e := by omega
  have h_loc_14487 : (2 * d) ^ 3 ≤ K := by
    have h_diff_20 : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ h_diff_20
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le h_le_3127)
      _ = K := h_loc_11550.symm
  have exc_101 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have mem_base_of_mem_dvr_localizations : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have h_ne_zero_1056 : 0 < β := by rw [h_arg_7427]; positivity
  have h_le_1699 : β ≤ 1 := by
    have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
    rw [div_one] at this
    exact this
  have form_nonneg_of_mem : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have has_matrix_derivative_at_ratio : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h_loc_8506 : 0 < κ := by linarith
  have h_le_4781 : κ + β ≤ d := by linarith
  have h_le_1871 : κ ≤ d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_loc_12605]; push_cast; ring
  have h_loc_21224 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_le_346
    linarith
  have h_lt_1240 : (0 : ℝ) < (e : ℝ) + 4 := by linarith
  have h_le_2881 : β * e = 32 * n * d ^ 2 := by
    rw [heR, h_arg_7427, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self mem_base_of_mem_dvr_localizations.ne', mul_one]
  have hrR : (r : ℝ) = 2 * n * (d + 1) * (t + 1) := by rw [h_loc_14630]; push_cast; ring
  have h_loc_20098 : β * r = 2 * n * (d + 1) := by
    rw [hrR, h_arg_7427, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self mem_base_of_mem_dvr_localizations.ne', mul_one]
  set η : ℝ := β / (4 * κ) with h_arg_14563
  have h_loc_7898 : 4 * κ * η = β := by
    rw [h_arg_14563, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) h_loc_8506).ne'
  have hlt_103 : 0 < η := div_pos h_ne_zero_1056 (by linarith)
  have h_le_7698 : 8 * η ≤ 1 := by linarith [mul_le_mul_of_nonneg_right h_loc_17468 hlt_103.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg h_ne_zero_1056.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * ((e : ℝ) + 4) / κ with h_arg_1444
  have h_loc_14541 : κ * x = (1 - η) * ((e : ℝ) + 4) := by
    rw [h_arg_1444, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_loc_8506.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_lt_1240.le) h_loc_8506.le
  have hnd : 0 ≤ (n : ℝ) * d * (d - κ) := mul_nonneg (by positivity) (by linarith)
  have h_loc_16489 : κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 4 + 16 * n * d) ≤ κ * ((e : ℝ) + 4) + 16 * n * d ^ 2 + 2 * β := by
          linarith
      _ = κ * ((e : ℝ) + 4) + β * e / 2 + 2 * β := by rw [h_le_2881]; ring
      _ = (κ + β / 2) * ((e : ℝ) + 4) := by ring
      _ ≤ ((κ + β) * (1 - η)) * ((e : ℝ) + 4) := mul_le_mul_of_nonneg_right hq h_lt_1240.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_loc_14541
  have dimension_eq : (e : ℝ) + 4 + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_loc_16489 h_loc_8506
  have hdx : (e : ℝ) + 4 + 16 * n * d ≤ d * x :=
    le_trans dimension_eq (mul_le_mul_of_nonneg_right h_le_4781 hx0)
  have h_loc_22074 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set N : ℕ := ⌊x⌋₊ with h_loc_22791
  have h_le_6503 : (N : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_149 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have polynomial_relations : 4 * n + 2 ≤ N := by
    have : ((4 * n + 1 : ℕ) : ℝ) < N := by push_cast; linarith
    have : 4 * n + 1 < N := by exact_mod_cast this
    omega
  set ν : ℕ := N - 2 with h_loc_3343
  set t₀ : ℕ := N + 2 - 4 * n with h_arg_5824
  have h_le_6071 : ν + 2 = N := by omega
  have h_loc_5291 : t₀ + 4 * n = N + 2 := by omega
  have h_loc_13817 : (ν : ℝ) + 2 = N := by exact_mod_cast h_le_6071
  have h_loc_11588 : (t₀ : ℝ) + 4 * n = N + 2 := by exact_mod_cast h_loc_5291
  have h_le_1864 : κ * N ≤ κ * x := mul_le_mul_of_nonneg_left h_le_6503 h_loc_8506.le
  have h_loc_12407 : (2 : ℝ) * N ≤ e + 4 := by
    linarith [mul_le_mul_of_nonneg_right h_loc_17468 (Nat.cast_nonneg N : (0 : ℝ) ≤ N), mul_nonneg hlt_103.le h_lt_1240.le]
  have h_loc_7281 : 2 * N ≤ e + 4 := by exact_mod_cast h_loc_12407
  have h_loc_14331 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d h_loc_14331
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := h_loc_11550.symm
  have h_loc_4624 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have h_lt_380 : (0 : ℝ) < k := by linarith
  have h_loc_19293 : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ h_lt_380]
    linarith
  have h_loc_8659 : 8 * (n : ℝ) / e ≤ η := by
    rw [div_le_iff₀ h_loc_21224]
    have h_loc_23426 : κ * (η * e) = 8 * n * d ^ 2 := by
      linear_combination ((e : ℝ) / 4) * h_loc_7898 + (1 / 4 : ℝ) * h_le_2881
    have h_loc_7055 : (d : ℝ) ≤ d ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ d by linarith) (show (0 : ℝ) ≤ d by linarith)]
    have : κ * (8 * n) ≤ κ * (η * e) := by
      rw [h_loc_23426]
      linarith [mul_le_mul_of_nonneg_right (le_trans h_le_1871 h_loc_7055) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact le_of_mul_le_mul_left this h_loc_8506
  have hs1 : κ * (((ν : ℝ) + 2) / ((e : ℝ) + 4)) ≤ 1 - η := by
    rw [h_loc_13817, mul_div_assoc', div_le_iff₀ h_lt_1240]
    linarith
  have h_loc_18314 := ridout_parameter_estimate_1 hC (d := d) (by omega) h_loc_17468 h_loc_24204 h_loc_21224 h_loc_8659 hlt_103
    (by positivity) hs1
  refine ⟨K, h, e, t₀, ν, ?_, ?_, by omega, by omega, h_loc_18314⟩
  · unfold effective_polynomial_estimate_1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ polynomial_elimination_degree_bound n d t by omega)) h_le_8629,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), rea_104, h_ne_zero_1056, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have weight_difference_bound : (κ + β) * (x - 4 * n - 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left h_le_4781 (by positivity : (0 : ℝ) ≤ 4 * n + 1),
        mul_le_mul_of_nonneg_right form_nonneg_of_mem (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold auxiliary_index_condition
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end w_arith.Roth_1
