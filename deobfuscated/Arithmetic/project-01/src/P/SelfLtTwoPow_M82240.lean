module

public import P.HeightBoundMono_M01867

@[expose] public section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open Finset

private lemma self_lt_two_pow_1 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma exp_sq_le_ackermann (t : ℕ) : 2 ^ ((t + 2) ^ 2) ≤ ack 26 t := by
  have h1 : (t + 2) ^ 2 ≤ ack 3 t := by
    have := ack_add_one_sq_lt_ack_add_three 0 t
    rw [ack_zero] at this
    simpa [add_assoc] using this
  have h2 : ∀ y, 2 ^ y ≤ ack 3 y := by
    intro y
    have hy : 0 < 2 ^ y := by positivity
    have h_loc_9582 : 2 ^ (y + 3) = 8 * 2 ^ y := by rw [pow_add]; ring
    rw [ack_three, h_loc_9582]
    omega
  calc 2 ^ ((t + 2) ^ 2) ≤ ack 3 (ack 3 t) := (h2 _).trans (ack_mono_right 3 h1)
    _ ≤ ack (max 3 3 + 2) t := (ack_ack_lt_ack_max_add_two 3 3 t).le
    _ ≤ ack 26 t := ack_mono_left t (by norm_num)

private lemma ack_le_ack_succ {x j t : ℕ} (ht : t ≤ ack 27 (x + j)) :
    ack 26 t ≤ ack 27 (x + (j + 1)) :=
  calc ack 26 t ≤ ack 26 (ack 27 (x + j)) := ack_mono_right 26 ht
    _ = ack 27 (x + (j + 1)) := (ack_succ_succ 26 (x + j)).symm

private lemma double_exponential_le_ackermann_1 {x j₁ j₂ k a b c : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k)
    (hc : ∀ t, a ≤ t → b ≤ t → c ≤ 2 ^ ((t + 2) ^ 2)) : c ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc _ (ha.trans (ack_mono_right 27 (by omega)))
    (hb.trans (ack_mono_right 27 (by omega)))).trans
    ((exp_sq_le_ackermann _).trans (ack_le_ack_succ le_rfl))

private lemma pow_le_two_pow_sq {a b t : ℕ} (ha : a ≤ t) (hb : b ≤ t) :
    a ^ b ≤ 2 ^ ((t + 2) ^ 2) :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (self_lt_two_pow_1 a).le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ ((t + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private lemma add_le_ack_of_lt {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a + b ≤ ack 27 (x + k) :=
  double_exponential_le_ackermann_1 ha hb h₁ h₂ fun t ha hb =>
    (show a + b ≤ (t + 2) ^ 2 by nlinarith).trans (self_lt_two_pow_1 _).le

private lemma mul_le_ack {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a * b ≤ ack 27 (x + k) :=
  double_exponential_le_ackermann_1 ha hb h₁ h₂ fun t ha hb =>
    (show a * b ≤ (t + 2) ^ 2 by nlinarith [Nat.mul_le_mul ha hb]).trans
      (self_lt_two_pow_1 _).le

private lemma pow_le_ack_of_lt {x j₁ j₂ k a b : ℕ} (ha : a ≤ ack 27 (x + j₁))
    (hb : b ≤ ack 27 (x + j₂)) (h₁ : j₁ < k) (h₂ : j₂ < k) : a ^ b ≤ ack 27 (x + k) :=
  double_exponential_le_ackermann_1 ha hb h₁ h₂ fun _ ha hb => pow_le_two_pow_sq ha hb

private lemma factorial_le_ack_of_lt {x j k a : ℕ} (ha : a ≤ ack 27 (x + j)) (h : j < k) :
    a.factorial ≤ ack 27 (x + k) :=
  double_exponential_le_ackermann_1 ha ha h h fun _ ha _ => (Nat.factorial_le_pow a).trans (pow_le_two_pow_sq ha ha)

private lemma ack_le_of_index_lt {x j k r a u : ℕ} (hr : r ≤ 26) (ha : a ≤ ack r u)
    (hu : u ≤ ack 27 (x + j)) (h : j < k) : a ≤ ack 27 (x + k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ha.trans ((ack_le_ack hr le_rfl).trans
    (ack_le_ack_succ (hu.trans (ack_mono_right 27 (by omega)))))

private lemma le_ack_of_le_add {x a : ℕ} (ha : a ≤ x + 27) : a ≤ ack 27 (x + 0) := by
  have := add_lt_ack 27 x
  rw [add_zero]
  omega

private lemma ackermann_shift_bound {x j a : ℕ} (ha : a ≤ ack 27 (x + j)) (hj : j ≤ 27) :
    a ≤ ack 40 x :=
  calc a ≤ ack 27 (ack 27 x) :=
        ha.trans (ack_mono_right 27 (by have := add_lt_ack 27 x; omega))
    _ ≤ ack (max 27 27 + 2) x := (ack_ack_lt_ack_max_add_two 27 27 x).le
    _ ≤ ack 40 x := ack_mono_left x (by norm_num)

private lemma abs_log_factor_le (D d : ℕ) :
    |arithmetic_degree_constant D d| ≤ ((D * d * (D + D.factorial) : ℕ) : ℝ) := by
  unfold arithmetic_degree_constant
  have h1 := Real.log_natCast_nonneg D
  have h2 := Real.log_natCast_nonneg D.factorial
  have h3 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D)
  have h4 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.factorial)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma ceil_log_bound_le_factorial_product {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} {g M d' A K : ℕ}
    (hN : N g M ≤ K) (hδ : δ g M ≤ K) (hb : 1 ≤ b g M * A) (hA : A ≤ K) :
    ⌈auxiliary_size_bound_1 N δ b g M d'⌉₊ ≤ d' * (K * K.factorial ^ (4 * g) + K) := by
  apply Nat.ceil_le.mpr
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h
      simp at hb
      linarith
    · exact h
  have h_loc_22436 : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have h_ne_zero_861 : (0 : ℝ) < A := by linarith
  have analytic_polynomial_condition_of_special_linear : 0 < b g M := by
    by_contra! h
    nlinarith
  have hinv : 1 / (A : ℝ) ≤ b g M := by rw [div_le_iff₀ h_ne_zero_861]; linarith
  have hu1 : 1 / (A : ℝ) ≤ 1 := by rw [div_le_one h_ne_zero_861]; exact h_loc_22436
  have hu0 : 0 < 1 / (A : ℝ) := by positivity
  have hsq : 1 / (A : ℝ) ≤ Real.sqrt (b g M) := by
    by_contra! h
    nlinarith [Real.sq_sqrt analytic_polynomial_condition_of_special_linear.le, Real.sqrt_nonneg (b g M)]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ g := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hp : 1 / (A : ℝ) ≤ (2 * Real.pi) ^ g * Real.sqrt (b g M) :=
    hsq.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hpi)
  have h_le_7154 : -Real.log A ≤ Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)) := by
    have := Real.log_le_log hu0 hp
    rwa [one_div, Real.log_inv] at this
  have h_le_7367 : Real.log A ≤ K :=
    (Real.log_le_self h_ne_zero_861.le).trans (by exact_mod_cast hA)
  have h_le_5243 : Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) ≤
      ((K * K.factorial ^ (4 * g) : ℕ) : ℝ) :=
    (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul hN (Nat.pow_le_pow_left (Nat.factorial_le hδ) _)))
  unfold auxiliary_size_bound_1
  calc (d' : ℝ) * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
        Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))
      ≤ d' * (((K * K.factorial ^ (4 * g) : ℕ) : ℝ) + K) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ = ((d' * (K * K.factorial ^ (4 * g) + K) : ℕ) : ℝ) := by push_cast; ring

theorem number_field_real_estimate_1 : ackermann_growth_condition_1 := by
  intro r M₁ C₁ L₁ L₂ R N δ b hr h_arg_14422 h_arg_1216 h_arg_8410 h_arg_11396 h_loc_15100 bN valuation_log_deriv_le_one map_polynomial_family_comp g n d
  unfold ack_add_five at h_arg_14422 h_arg_1216 h_arg_8410 h_arg_11396 h_loc_15100 bN valuation_log_deriv_le_one map_polynomial_family_comp
  dsimp only [dedekind_degree_bound_of_functions]
  set x := g + n + d + 5 with hx
  set M := 8 * (M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g))) with hM
  set D := auxiliary_number_field_degree_bound M g d with hD
  set K := ack 26 (g + M + 5) with hK
  set Q := ack 26 (g + n + M + D * d + 5) with hQ
  have hsum : ∑ d' ∈ range (D * d + 1), (C₁ g n M d' + ⌈auxiliary_size_bound_1 N δ b g M d'⌉₊) ≤
      (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
    calc _ ≤ (range (D * d + 1)).card • (Q + D * d * (K * K.factorial ^ (4 * g) + K)) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun d' hd' => ?_
          have h_le_1607 : d' ≤ D * d := Nat.lt_succ_iff.mp (mem_range.mp hd')
          refine Nat.add_le_add ((h_arg_1216 g n M d').trans (ack_le_ack hr (by omega))) ?_
          exact (ceil_log_bound_le_factorial_product ((bN g M).trans (ack_le_ack hr le_rfl))
            ((valuation_log_deriv_le_one g M).trans (ack_le_ack hr le_rfl)) (map_polynomial_family_comp g M) (ack_le_ack hr le_rfl)).trans
            (Nat.mul_le_mul_right _ h_le_1607)
      _ = _ := by rw [card_range, smul_eq_mul]
  have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_loc_17422 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |arithmetic_degree_constant D d| +
      ∑ d' ∈ range (D * d + 1), ((C₁ g n M d' + ⌈auxiliary_size_bound_1 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
      (((g + 1) * (D * d * (D + D.factorial)) +
        (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
    have h1 : ((g : ℝ) + 1 / ((n : ℝ) + 1)) * |arithmetic_degree_constant D d| ≤
        ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) :=
      mul_le_mul (by linarith) (abs_log_factor_le D d) (abs_nonneg _) (by positivity)
    have h2 : ∑ d' ∈ range (D * d + 1),
        ((C₁ g n M d' + ⌈auxiliary_size_bound_1 N δ b g M d'⌉₊ : ℕ) : ℝ) ≤
        (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum
    calc _ ≤ ((g : ℝ) + 1) * ((D * d * (D + D.factorial) : ℕ) : ℝ) +
          (((D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) : ℕ) : ℝ) :=
          add_le_add h1 h2
      _ = _ := by push_cast; ring
  refine Nat.ceil_le.mpr (h_loc_17422.trans (Nat.cast_le.mpr (ackermann_shift_bound (j := 20) ?_ (by norm_num))))
  have hg : g ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have hn : n ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have hd : d ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have h1 : 1 ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have h2 : 2 ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have h4 : 4 ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have h5 : 5 ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have h_loc_9582 : 8 ≤ ack 27 (x + 0) := le_ack_of_le_add (by omega)
  have hM₁ : M₁ g n ≤ ack 27 (x + 1) :=
    ack_le_of_index_lt hr (h_arg_14422 g n) (le_ack_of_le_add (by omega)) (by norm_num)
  have hL₁ : L₁ g ≤ ack 27 (x + 1) :=
    ack_le_of_index_lt hr (h_arg_8410 g) (le_ack_of_le_add (by omega)) (by norm_num)
  have hL₂ : L₂ g ≤ ack 27 (x + 1) :=
    ack_le_of_index_lt hr (h_arg_11396 g) (le_ack_of_le_add (by omega)) (by norm_num)
  have hR : R g ≤ ack 27 (x + 1) :=
    ack_le_of_index_lt hr (h_loc_15100 g) (le_ack_of_le_add (by omega)) (by norm_num)
  have hP : L₁ g * L₂ g * R g ≤ ack 27 (x + 3) :=
    mul_le_ack (mul_le_ack hL₁ hL₂ (j₁ := 1) (j₂ := 1) (k := 2) (by norm_num) (by norm_num)) hR
      (by norm_num) (by norm_num)
  have h_loc_18133 : L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g) ≤ ack 27 (x + 4) :=
    mul_le_ack hP hP (by norm_num) (by norm_num)
  have h_loc_3537 : M₁ g n * (L₁ g * L₂ g * R g * (L₁ g * L₂ g * R g)) ≤ ack 27 (x + 5) :=
    mul_le_ack hM₁ h_loc_18133 (by norm_num) (by norm_num)
  have hMb : M ≤ ack 27 (x + 6) := mul_le_ack h_loc_9582 h_loc_3537 (by norm_num) (by norm_num)
  have hM2 : M ^ 2 ≤ ack 27 (x + 7) := pow_le_ack_of_lt hMb h2 (by norm_num) (by norm_num)
  have h_loc_11125 : 4 * M ^ 2 ≤ ack 27 (x + 8) := mul_le_ack h4 hM2 (by norm_num) (by norm_num)
  have h2g : 2 * g ≤ ack 27 (x + 1) := mul_le_ack h2 hg (by norm_num) (by norm_num)
  have hlo_148 : (4 * M ^ 2) ^ (2 * g) ≤ ack 27 (x + 9) :=
    pow_le_ack_of_lt h_loc_11125 h2g (by norm_num) (by norm_num)
  have hfac : ((4 * M ^ 2) ^ (2 * g)).factorial ≤ ack 27 (x + 10) :=
    factorial_le_ack_of_lt hlo_148 (by norm_num)
  have h_loc_23842 : d * (4 * M ^ 2) ≤ ack 27 (x + 9) := mul_le_ack hd h_loc_11125 (by norm_num) (by norm_num)
  have height_bound_prod : ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) ≤ ack 27 (x + 11) :=
    mul_le_ack hfac h_loc_23842 (by norm_num) (by norm_num)
  have h_loc_20842 : D ≤ ack 27 (x + 12) := by
    rw [hD, auxiliary_number_field_degree_bound]
    exact add_le_ack_of_lt height_bound_prod h_loc_11125 (by norm_num) (by norm_num)
  have h_le_2598 : D * d ≤ ack 27 (x + 13) := mul_le_ack h_loc_20842 hd (by norm_num) (by norm_num)
  have h_le_8841 : g + M ≤ ack 27 (x + 7) := add_le_ack_of_lt hg hMb (by norm_num) (by norm_num)
  have h_le_992 : g + M + 5 ≤ ack 27 (x + 8) := add_le_ack_of_lt h_le_8841 h5 (by norm_num) (by norm_num)
  have h_le_5319 : K ≤ ack 27 (x + 9) := ack_le_of_index_lt le_rfl le_rfl h_le_992 (by norm_num)
  have hKf : K.factorial ≤ ack 27 (x + 10) := factorial_le_ack_of_lt h_le_5319 (by norm_num)
  have h_le_1744 : 4 * g ≤ ack 27 (x + 1) := mul_le_ack h4 hg (by norm_num) (by norm_num)
  have h_loc_8746 : K.factorial ^ (4 * g) ≤ ack 27 (x + 11) :=
    pow_le_ack_of_lt hKf h_le_1744 (by norm_num) (by norm_num)
  have h_le_7632 : K * K.factorial ^ (4 * g) ≤ ack 27 (x + 12) :=
    mul_le_ack h_le_5319 h_loc_8746 (by norm_num) (by norm_num)
  have hKK' : K * K.factorial ^ (4 * g) + K ≤ ack 27 (x + 13) :=
    add_le_ack_of_lt h_le_7632 h_le_5319 (by norm_num) (by norm_num)
  have h_le_4333 : D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 14) :=
    mul_le_ack h_le_2598 hKK' (by norm_num) (by norm_num)
  have hgn : g + n ≤ ack 27 (x + 1) := add_le_ack_of_lt hg hn (by norm_num) (by norm_num)
  have h_le_7675 : g + n + M ≤ ack 27 (x + 7) := add_le_ack_of_lt hgn hMb (by norm_num) (by norm_num)
  have h_le_7196 : g + n + M + D * d ≤ ack 27 (x + 14) :=
    add_le_ack_of_lt h_le_7675 h_le_2598 (by norm_num) (by norm_num)
  have h_le_2950 : g + n + M + D * d + 5 ≤ ack 27 (x + 15) :=
    add_le_ack_of_lt h_le_7196 h5 (by norm_num) (by norm_num)
  have hQb : Q ≤ ack 27 (x + 16) := ack_le_of_index_lt le_rfl le_rfl h_le_2950 (by norm_num)
  have h_loc_5629 : Q + D * d * (K * K.factorial ^ (4 * g) + K) ≤ ack 27 (x + 17) :=
    add_le_ack_of_lt hQb h_le_4333 (by norm_num) (by norm_num)
  have h_le_754 : D * d + 1 ≤ ack 27 (x + 14) := add_le_ack_of_lt h_le_2598 h1 (by norm_num) (by norm_num)
  have hS : (D * d + 1) * (Q + D * d * (K * K.factorial ^ (4 * g) + K)) ≤ ack 27 (x + 18) :=
    mul_le_ack h_le_754 h_loc_5629 (by norm_num) (by norm_num)
  have hDf : D.factorial ≤ ack 27 (x + 13) := factorial_le_ack_of_lt h_loc_20842 (by norm_num)
  have h_le_7114 : D + D.factorial ≤ ack 27 (x + 14) := add_le_ack_of_lt h_loc_20842 hDf (by norm_num) (by norm_num)
  have hdisc : D * d * (D + D.factorial) ≤ ack 27 (x + 15) :=
    mul_le_ack h_le_2598 h_le_7114 (by norm_num) (by norm_num)
  have hg1 : g + 1 ≤ ack 27 (x + 1) := add_le_ack_of_lt hg h1 (by norm_num) (by norm_num)
  have h_le_3010 : (g + 1) * (D * d * (D + D.factorial)) ≤ ack 27 (x + 16) :=
    mul_le_ack hg1 hdisc (by norm_num) (by norm_num)
  exact add_le_ack_of_lt h_le_3010 hS (by norm_num) (by norm_num)

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
