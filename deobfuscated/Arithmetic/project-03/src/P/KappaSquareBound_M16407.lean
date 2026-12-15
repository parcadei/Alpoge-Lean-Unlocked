module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1


private theorem kappa_square_bound {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (h_loc_17468 : 2 ≤ κ)
    (h_loc_24204 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have h_loc_8506 : 0 < κ := by linarith
  have wed_100 : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with h_loc_17518
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [h_loc_17518]
    field_simp
    ring
  have harnack_imaginary_part : a ≤ 1 := by
    rw [h_loc_17518, div_le_one wed_100]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have ten_101 : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [ten_101, mul_div_assoc', div_le_one (by positivity)]
    exact h_loc_24204
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have h_mem_2195 : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [h_loc_17518]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna wed_100.le]

private theorem kappa_parameter_estimate {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (h_loc_17468 : 2 ≤ κ)
    (h_lt_675 : κ < d) (h_loc_24204 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (h_le_316 : κ * ν ≤ (1 - η) * e) (h_loc_8659 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have h_loc_8506 : 0 < κ := by linarith
  have form_nonneg_of_mem : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := kappa_square_bound hd h_loc_17468 h_loc_24204
  set lam : ℝ := κ - 2 with homogeneous_pred
  have h_le_6593 : 0 ≤ lam := by linarith
  have h_lt_609 : 0 < lam := by
    rcases h_le_6593.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have h_loc_14487 : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have coefficient_linear_map_3 : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left h_le_316 h_le_6593
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← h_loc_8659]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 h_loc_8506.le
    have h4 : 2 + lam = κ := by rw [homogeneous_pred]; ring
    rw [h4]
    nlinarith
  have h_ne_zero_861 : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have h_le_7863 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ coefficient_linear_map_3 h_ne_zero_861 two_ne_zero
  have ten_101 : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ h_le_7863 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [homogeneous_pred]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at ten_101
  have has_matrix_derivative_at_ratio : 0 < d := by linarith
  have h_lt_1138 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have h_loc_3471 : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left ten_101 has_matrix_derivative_at_ratio
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right h_loc_24204 hB
  exact lt_of_mul_lt_mul_left h_loc_3471 h_lt_1138.le

theorem natural_polynomial_bound : auxiliary_polynomial_lifting := by
  intro n d t hn hd κ hκ hβ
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
  have h_lt_675 : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [h_loc_12605]; push_cast; ring
  have h_loc_21224 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast h_le_346
    linarith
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
  set x : ℝ := (1 - η) * (e : ℝ) / κ with h_arg_1444
  have h_loc_14541 : κ * x = (1 - η) * (e : ℝ) := by
    rw [h_arg_1444, mul_div_assoc']
    exact mul_div_cancel_left₀ _ h_loc_8506.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) h_loc_21224.le) h_loc_8506.le
  have h_loc_16489 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right h_le_1871 (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [h_le_2881]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq h_loc_21224.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * h_loc_14541
  have dimension_eq : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left h_loc_16489 h_loc_8506
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans dimension_eq (mul_le_mul_of_nonneg_right h_le_4781 hx0)
  have h_loc_22074 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with h_loc_3343
  have h_loc_24643 : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have h_lt_1195 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have h_le_6321 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν - 4 * (n - 1) with h_arg_5824
  have h_loc_5291 : t₀ + 4 * n = ν + 4 := by omega
  have h_loc_11588 : (t₀ : ℝ) + 4 * n = ν + 4 := by exact_mod_cast h_loc_5291
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left h_loc_24643 h_loc_8506.le
  have h_loc_13327 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right h_loc_17468 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν), mul_nonneg hlt_103.le h_loc_21224.le]
  have h_le_8404 : 2 * ν ≤ e := by exact_mod_cast h_loc_13327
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
  have h_loc_8659 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * h_loc_7898 + (1 / 4 : ℝ) * h_le_2881
  have h_loc_18314 := kappa_parameter_estimate (n := n) (d := (d : ℝ)) (by omega) has_matrix_derivative_at_ratio h_loc_17468 h_lt_675 h_loc_24204 h_loc_21224
    (Nat.cast_nonneg ν) (by linarith) h_loc_8659
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, h_loc_18314⟩
  · unfold effective_polynomial_estimate_1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      le_trans (Nat.mul_le_mul_left _ (show K + e ≤ polynomial_elimination_degree_bound n d t by omega)) h_le_8629,
      le_trans (Nat.mul_le_mul_left d (Nat.sub_le t₀ 1)) (by omega), rea_104, h_ne_zero_1056, ?_, by linarith, ?_⟩
    · push_cast
      linarith
    · have weight_difference_bound : (κ + β) * (x - 4 * n + 1) ≤ (κ + β) * ((t₀ : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hnd : (κ + β) * (4 * n - 1) ≤ d * (4 * n - 1) :=
        mul_le_mul_of_nonneg_right h_le_4781 (by linarith)
      linarith [mul_le_mul_of_nonneg_right form_nonneg_of_mem (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  · unfold auxiliary_index_condition
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end w_arith.Roth_1
