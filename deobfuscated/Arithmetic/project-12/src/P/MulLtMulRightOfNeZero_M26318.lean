import P.NumberFieldCoordinateConditions_M36523

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
theorem mul_lt_mul_right_of_ne_zero_2 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem mul_lt_mul_left_of_ne_zero_2 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_lt_mul_right_of_ne_zero_2 h hc

theorem lt_of_mul_lt_mul_right_1 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem lt_of_mul_lt_mul_left_3 {a b c : Γ} (h : c * a < c * b) : a < b :=
  lt_of_mul_lt_mul_right_1 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem le_of_mul_le_mul_left_4 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem lt_mul_pow_of_scaled_div_lt {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem normalized_product_sq (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem div_sq_mul_div_sq (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem normalized_cube_div_sq (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem mul_mul_fourth_power (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem seventh_mul_sixth (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem factor_seventh_power_1 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem collect_ninth_power (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem split_thirteenth_power (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem minor_skew (a : Fin 4 → F) (i j : Fin 4) : exi_101 D a j i = -exi_101 D a i j := by
  simp only [exi_101]; ring

theorem minor_self (a : Fin 4 → F) (i : Fin 4) : exi_101 D a i i = 0 := by
  simp only [exi_101]; ring

theorem minor_linear_relation_1 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * exi_101 D a i j = a j * exi_101 D a i k - a i * exi_101 D a j k := by
  simp only [exi_101]; ring

theorem deriv_pow_eight (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem weighted_minor_difference [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * exi_101 D b 2 3 = b 0 ^ 7 * exi_101 D b 0 3 - b 1 ^ 7 * exi_101 D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, deriv_pow_eight D, deriv_pow_eight D, deriv_pow_eight D, deriv_pow_eight D] at h
    exact h
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_loc_9582
  simp only [exi_101]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem derivation_det_zero (a c : Fin 4 → F) :
    row_100 D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold row_100; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem coefficient_det_omit_third (a c : Fin 4 → F) :
    row_100 D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold row_100; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem coefficient_det_omit_fourth (a c : Fin 4 → F) :
    row_100 D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold row_100; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem coefficient_det_swap_blocks (x y : Fin 4 → F) :
    row_100 D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = row_100 D x y 2 := by
  rw [derivation_det_zero, coefficient_det_omit_third]; simp [Matrix.det_fin_three] <;> ring
theorem coefficient_det_reverse (x y : Fin 4 → F) :
    row_100 D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -row_100 D x y 3 := by
  rw [derivation_det_zero, coefficient_det_omit_fourth]; simp [Matrix.det_fin_three] <;> ring
theorem coefficient_det_swap_pairs (x y : Fin 4 → F) :
    row_100 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -row_100 D x y 3 := by
  rw [coefficient_det_omit_third, coefficient_det_omit_fourth]; simp [Matrix.det_fin_three] <;> ring

theorem comp_vec_four (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem minor_transform_two (δ : F → F) (b : Fin 4 → F) : ExtValProp.m768693 D δ (ExtValProp.tra_100 2 b) 0 = ExtValProp.m768693 D δ b 2 := by
  show 4 * row_100 D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * row_100 D b (δ ∘ b) 2
  rw [comp_vec_four δ b 2 3 0 1, coefficient_det_swap_blocks]
theorem minor_transform_three (δ : F → F) (b : Fin 4 → F) : ExtValProp.m768693 D δ (ExtValProp.tra_100 3 b) 0 = -ExtValProp.m768693 D δ b 3 := by
  show 4 * row_100 D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * row_100 D b (δ ∘ b) 3)
  rw [comp_vec_four δ b 3 2 1 0, coefficient_det_reverse]; ring
theorem minor_transform_one_1 (δ : F → F) (b : Fin 4 → F) : ExtValProp.m768693 D δ (ExtValProp.tra_100 1 b) 2 = -ExtValProp.m768693 D δ b 3 := by
  show 4 * row_100 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * row_100 D b (δ ∘ b) 3)
  rw [comp_vec_four δ b 1 0 3 2, coefficient_det_swap_pairs]; ring

theorem height_eq_of_range_eq_1 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : n746359 w c = n746359 w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact valuation_le_sup w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact valuation_le_sup w c i
end

end w_arith.ValueGroupArithmetic

namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem generic_derivative_height_estimate [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : ExtValProp.Com_101 D b)
    {X : Γ} (hem : ExtValProp.e721402 w b < 1) (h1 : (ExtValProp.e721402 w b * f670928 D w b) ^ 2 ≤ X)
    (h2 : ExtValProp.exists_factorial_unit_bound D w b * f670928 D w b ≤ X) (h3 : ExtValProp.dis_105 D w δ b < X) :
    ExtValProp.exi_136 D w δ b 2 ^ 2 < X ∧ ExtValProp.exists_factorial_unit_bound D w b * f670928 D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, n746359 w b = N := ⟨_, rfl⟩
  obtain ⟨E, h_loc_18923⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, h_le_2281⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact valuation_le_sup w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have h_lt_359 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have h_ne_zero_828 : ∀ i j, w (exi_101 D b i j) ≤ E := fun i j => by
    rw [← h_loc_18923]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_lt_370 : w (exi_101 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.mat_109 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_lt_370) (h_ne_zero_828 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have analytic_polynomial_condition_of_special_linear : w (b 0) ≤ M := by rw [← h_le_2281]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← h_le_2281]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold ExtValProp.e721402 at h
    rw [hNe, h_le_2281] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have h_loc_7209 : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have h_le_6370 : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h_loc_21736 : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold ExtValProp.e721402 f670928 at h
    rw [hNe, h_le_2281, h_loc_18923, normalized_product_sq] at h
    exact (div_le_iff₀ (h_lt_359 6)).1 h
  have h2' : w (exi_101 D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold ExtValProp.exists_factorial_unit_bound f670928 at h
    rw [hNe, h_loc_18923, div_sq_mul_div_sq] at h
    exact (div_le_iff₀ (h_lt_359 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' analytic_polynomial_condition_of_special_linear 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have h_loc_18397 : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' analytic_polynomial_condition_of_special_linear 8
  have h_le_3513 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h_le_1338 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := exists_valuation_eq_sup w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans analytic_polynomial_condition_of_special_linear) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply valuations_eq_max_of_pow_sub_lt w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe h_le_3513
  obtain ⟨exists_norm_reduction, h_le_4175⟩ := h23
  have ope_100 : ∀ i j, w (exi_101 D b j i) = w (exi_101 D b i j) := fun i j => by
    rw [minor_skew D, Valuation.map_neg]
  have h_le_4822 : N * w (exi_101 D b 0 1) ≤ M * E := by
    have h := congrArg w (minor_linear_relation_1 D b 0 1 3)
    rw [map_mul, h_le_4175] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (h_ne_zero_828 0 3)
    · exact mul_le_mul' analytic_polynomial_condition_of_special_linear (h_ne_zero_828 1 3)
  have h_le_4967 : N ^ 7 * w (exi_101 D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (weighted_minor_difference D b s.eq)
    rw [map_mul, map_pow, exists_norm_reduction] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' analytic_polynomial_condition_of_special_linear 7) (h_ne_zero_828 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (h_ne_zero_828 1 3)
  have h_le_1737 : N * w (exi_101 D b 0 3) ≤ max (N * w (exi_101 D b 0 2)) (M * w (exi_101 D b 2 3)) := by
    have h := congrArg w (minor_linear_relation_1 D b 0 3 2)
    rw [map_mul, exists_norm_reduction] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' h_le_4175.le le_rfl
    · exact mul_le_mul' analytic_polynomial_condition_of_special_linear (ope_100 2 3).le
  have NoetherianPrimeIdeals : N * w (exi_101 D b 1 2) ≤ max (N * w (exi_101 D b 1 3)) (M * w (exi_101 D b 2 3)) := by
    have h := congrArg w (minor_linear_relation_1 D b 1 2 3)
    rw [map_mul, h_le_4175] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' exists_norm_reduction.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have eq_zero_or_one_1 : w (exi_101 D b 0 1) < E :=
    lt_of_mul_lt_mul_left_3 (lt_of_le_of_lt h_le_4822 (mul_lt_mul_right_of_ne_zero_2 hMN hE))
  have h_lt_1090 : w (exi_101 D b 2 3) < E :=
    lt_of_mul_lt_mul_left_3 (lt_of_le_of_lt h_le_4967 (mul_lt_mul_right_of_ne_zero_2 h_le_1338 hE))
  have h_le_4043 : w (exi_101 D b 0 3) ≤ max (w (exi_101 D b 0 2)) (w (exi_101 D b 2 3)) :=
    le_of_mul_le_mul_left_4 (h_le_1737.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_le_4390 : w (exi_101 D b 1 2) ≤ max (w (exi_101 D b 1 3)) (w (exi_101 D b 2 3)) :=
    le_of_mul_le_mul_left_4 (NoetherianPrimeIdeals.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_loc_6260 : ∀ k, ExtValProp.val_173 D w δ (ExtValProp.tra_100 k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => ExtValProp.val_173 D w δ (ExtValProp.tra_100 k b)) (Finset.mem_univ k)) h3
  have par_101 : w (ExtValProp.m768693 D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := h_loc_6260 2
    have hA : n746359 w (ExtValProp.tra_100 2 b) = N := by rw [← hNe]; exact tuple_max_swap_pairs w b
    have h0 : w (ExtValProp.tra_100 2 b 0) = n746359 w (ExtValProp.tra_100 2 b) := by rw [hA]; exact exists_norm_reduction
    unfold ExtValProp.val_173 at h
    rw [if_pos h0, hA] at h
    have e : ExtValProp.gro_100 D δ (ExtValProp.tra_100 2 b) = (ExtValProp.m768693 D δ (ExtValProp.tra_100 2 b) 0 ^ 2 +
        b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, exists_norm_reduction] at h
    have h' := lt_mul_pow_of_scaled_div_lt hN 6 h
    have hT : w (b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, h_le_4175, ope_100 1 3]
      calc N * w (b 0) * w (exi_101 D b 1 3) * w (exi_101 D b 0 1)
          ≤ N * M * (w (exi_101 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl analytic_polynomial_condition_of_special_linear) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_ne_zero_828 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_of_ne_zero_2 (mul_lt_mul_left_of_ne_zero_2 hMN hN) h_loc_7209
        _ = X * N ^ 6 := mul_mul_fourth_power X N
    rw [← minor_transform_two D δ b, ← map_pow]
    have e2 : ExtValProp.m768693 D δ (ExtValProp.tra_100 2 b) 0 ^ 2 = (ExtValProp.m768693 D δ (ExtValProp.tra_100 2 b) 0 ^ 2 +
        b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) - b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have thr_100 : w (ExtValProp.m768693 D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := h_loc_6260 3
    have hA : n746359 w (ExtValProp.tra_100 3 b) = N := by
      rw [← hNe]
      refine height_eq_of_range_eq_1 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (ExtValProp.tra_100 3 b 0) = n746359 w (ExtValProp.tra_100 3 b) := by rw [hA]; exact h_le_4175
    unfold ExtValProp.val_173 at h
    rw [if_pos h0, hA] at h
    have e : ExtValProp.gro_100 D δ (ExtValProp.tra_100 3 b) = (ExtValProp.m768693 D δ (ExtValProp.tra_100 3 b) 0 ^ 2 +
        b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, h_le_4175] at h
    have h' := lt_mul_pow_of_scaled_div_lt hN 6 h
    have hT : w (b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, exists_norm_reduction, ope_100 0 2, ope_100 0 1]
      calc N * w (b 1) * w (exi_101 D b 0 2) * w (exi_101 D b 0 1)
          ≤ N * M * (w (exi_101 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_ne_zero_828 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := mul_lt_mul_right_of_ne_zero_2 (mul_lt_mul_left_of_ne_zero_2 hMN hN) h_loc_7209
        _ = X * N ^ 6 := mul_mul_fourth_power X N
    have spe_100 : ExtValProp.m768693 D δ b 3 = -ExtValProp.m768693 D δ (ExtValProp.tra_100 3 b) 0 := by rw [minor_transform_three D δ b]; ring
    rw [spe_100, Valuation.map_neg, ← map_pow]
    have e2 : ExtValProp.m768693 D δ (ExtValProp.tra_100 3 b) 0 ^ 2 = (ExtValProp.m768693 D δ (ExtValProp.tra_100 3 b) 0 ^ 2 +
        b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0) - b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (exi_101 D b 1 3) * w (exi_101 D b 0 1) < X * N ^ 4 := by
    have h := h_loc_6260 0
    have hA : n746359 w (ExtValProp.tra_100 0 b) = N := hNe
    have form_nonneg_of_mem : ¬ w (ExtValProp.tra_100 0 b 0) = n746359 w (ExtValProp.tra_100 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt analytic_polynomial_condition_of_special_linear hMN)
    have nor_101 : w (ExtValProp.tra_100 0 b 2) = n746359 w (ExtValProp.tra_100 0 b) := by rw [hA]; exact exists_norm_reduction
    unfold ExtValProp.val_173 at h
    rw [if_neg form_nonneg_of_mem, if_pos nor_101, hA] at h
    have e : ExtValProp.dis_108 D δ (ExtValProp.tra_100 0 b) = (b 0 ^ 7 * ExtValProp.m768693 D δ b 2 ^ 2 + exi_101 D b 1 3 *
        (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * exi_101 D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, exists_norm_reduction] at h
    have h' := lt_mul_pow_of_scaled_div_lt hN 13 h
    have hA1 : w (b 0 ^ 7 * ExtValProp.m768693 D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (ExtValProp.m768693 D δ b 2) ^ 2 ≤ N ^ 7 * w (ExtValProp.m768693 D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_of_ne_zero_2 par_101 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := seventh_mul_sixth X N
    have hA2 : w (exi_101 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * exi_101 D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (exi_101 D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (exi_101 D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_ne_zero_828 1 3) (mul_le_mul' (mul_le_mul' hbe analytic_polynomial_condition_of_special_linear) (h_ne_zero_828 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := factor_seventh_power_1 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_loc_21736
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_of_ne_zero_2 h_le_1338 h_le_6370
        _ = X * N ^ 13 := seventh_mul_sixth X N
    have spe_100 : exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1) = (b 0 ^ 7 * ExtValProp.m768693 D δ b 2 ^ 2 + exi_101 D b 1 3 *
        (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * exi_101 D b 1 3)) -
        b 0 ^ 7 * ExtValProp.m768693 D δ b 2 ^ 2 - exi_101 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * exi_101 D b 1 3) := by ring
    have h_loc_3471 : w (exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1)) < X * N ^ 13 := by
      rw [spe_100]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, exists_norm_reduction, h_le_4175, collect_ninth_power, split_thirteenth_power] at h_loc_3471
    exact lt_of_mul_lt_mul_right_1 h_loc_3471
  have h_ne_143 : w (exi_101 D b 0 2) * w (exi_101 D b 0 1) < X * N ^ 4 := by
    have h := h_loc_6260 1
    have hA : n746359 w (ExtValProp.tra_100 1 b) = N := by
      rw [← hNe]
      refine height_eq_of_range_eq_1 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have form_nonneg_of_mem : ¬ w (ExtValProp.tra_100 1 b 0) = n746359 w (ExtValProp.tra_100 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have nor_101 : w (ExtValProp.tra_100 1 b 2) = n746359 w (ExtValProp.tra_100 1 b) := by rw [hA]; exact h_le_4175
    unfold ExtValProp.val_173 at h
    rw [if_neg form_nonneg_of_mem, if_pos nor_101, hA] at h
    have e : ExtValProp.dis_108 D δ (ExtValProp.tra_100 1 b) = (b 1 ^ 7 * ExtValProp.m768693 D δ (ExtValProp.tra_100 1 b) 2 ^ 2 + exi_101 D b 0 2 *
        (b 3 ^ 8 * b 2 * exi_101 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * exi_101 D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, minor_transform_one_1 D δ b, map_div₀, map_pow, h_le_4175] at h
    have h' := lt_mul_pow_of_scaled_div_lt hN 13 h
    have hA1 : w (b 1 ^ 7 * (-ExtValProp.m768693 D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (ExtValProp.m768693 D δ b 3) ^ 2 ≤ N ^ 7 * w (ExtValProp.m768693 D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_left_of_ne_zero_2 thr_100 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := seventh_mul_sixth X N
    have hA2 : w (exi_101 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * exi_101 D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (exi_101 D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (exi_101 D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_ne_zero_828 0 2) (mul_le_mul' (mul_le_mul' h_loc_18397 hb1) (h_ne_zero_828 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := factor_seventh_power_1 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_loc_21736
        _ < N ^ 7 * (X * N ^ 6) := mul_lt_mul_right_of_ne_zero_2 h_le_1338 h_le_6370
        _ = X * N ^ 13 := seventh_mul_sixth X N
    have spe_100 : exi_101 D b 0 2 * (b 3 ^ 8 * b 2 * exi_101 D b 1 0) = (b 1 ^ 7 * (-ExtValProp.m768693 D δ b 3) ^ 2 + exi_101 D b 0 2 *
        (b 3 ^ 8 * b 2 * exi_101 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * exi_101 D b 0 2)) -
        b 1 ^ 7 * (-ExtValProp.m768693 D δ b 3) ^ 2 - exi_101 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * exi_101 D b 0 2) := by ring
    have h_loc_3471 : w (exi_101 D b 0 2 * (b 3 ^ 8 * b 2 * exi_101 D b 1 0)) < X * N ^ 13 := by
      rw [spe_100]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, h_le_4175, exists_norm_reduction, ope_100 0 1, collect_ninth_power, split_thirteenth_power] at h_loc_3471
    exact lt_of_mul_lt_mul_right_1 h_loc_3471
  have h_lt_910 : w (exi_101 D b 0 1) * w (exi_101 D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (mul_lt_mul_left_of_ne_zero_2 eq_zero_or_one_1 h_lt_370) h2'
  have IntegralMatrixPolynomials_1 : w (exi_101 D b 0 1) * w (exi_101 D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (mul_lt_mul_left_of_ne_zero_2 h_lt_1090 h_lt_370) h2'
  have h_lt_511 : w (exi_101 D b 0 1) * w (exi_101 D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact h_ne_143
  have PolynomialFactorization_1 : w (exi_101 D b 0 1) * w (exi_101 D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (exi_101 D b i i) = 0 := fun i => by rw [minor_self D, map_zero]
  have key : ∀ i j, w (exi_101 D b i j) ≤ w (exi_101 D b 0 2) ∨ w (exi_101 D b i j) ≤ w (exi_101 D b 1 3) ∨
      w (exi_101 D b i j) ≤ w (exi_101 D b 0 1) ∨ w (exi_101 D b i j) ≤ w (exi_101 D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (ope_100 _ _))
      | exact Or.inr (Or.inl (le_of_eq (ope_100 _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (ope_100 _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (ope_100 _ _))))
      | exact (le_max_iff.1 h_le_4043).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((ope_100 _ _).trans_le h_le_4043)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 h_le_4390).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((ope_100 _ _).trans_le h_le_4390)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (exi_101 D b 0 1) * w (exi_101 D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_lt_511
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) PolynomialFactorization_1
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_lt_910
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) IntegralMatrixPolynomials_1
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
  rw [h_loc_18923] at hq
  have h_lt_618 : w (exi_101 D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold ExtValProp.exi_136 ExtValProp.exists_factorial_unit_bound f670928
  rw [hNe, h_loc_18923, div_sq_mul_div_sq, normalized_cube_div_sq]
  exact ⟨(div_lt_iff₀ (h_lt_359 6)).2 par_101, (div_lt_iff₀ (h_lt_359 4)).2 h_lt_618⟩

theorem local_matrix_subgroup_holds : h_arg_14255.local_matrix_subgroup := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact generic_derivative_height_estimate w δ s hem h1 h2 h3

end
end w_arith.ValueGroupArithmetic
