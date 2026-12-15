module
public import P.CompareCompatibleMatrixImages_M43053

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

theorem integer_log_eq_real_log {x : ℤ} (h : 1 ≤ x) : w_arith.derivation_finset_prod x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold w_arith.derivation_finset_prod
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem log_height_neg (x : ℤ) : w_arith.derivation_finset_prod (-x) = w_arith.derivation_finset_prod x := by
  unfold w_arith.derivation_finset_prod
  push_cast
  rw [abs_neg]

theorem derivation_product_abs (x : ℤ) : w_arith.derivation_finset_prod |x| = w_arith.derivation_finset_prod x := by
  unfold w_arith.derivation_finset_prod
  push_cast
  rw [abs_abs]

theorem arithmetic_derivation_pow {d : ℤ} (hd : d ≠ 0) (E : ℕ) : w_arith.derivation_finset_prod (d ^ E) = E * w_arith.derivation_finset_prod d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold w_arith.derivation_finset_prod
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem exists_arithmetic_progression_log_approximation {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ w_arith.derivation_finset_prod (1 + n * m) ∧ w_arith.derivation_finset_prod (1 + n * m) ≤ X + w_arith.derivation_finset_prod m + 2 ∧
      w_arith.derivation_finset_prod n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have intertwine_transformed_operator : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have h_loc_23855 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_loc_19003 : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast h_loc_19003
  have h_loc_11407 : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have wed_100 : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, h_loc_11407, ?_, ?_, ?_⟩
  · rw [integer_log_eq_real_log wed_100]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [integer_log_eq_real_log wed_100, integer_log_eq_real_log hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 intertwine_transformed_operator) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [integer_log_eq_real_log h_loc_11407]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

theorem w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.symplectic_ideal_parameter_criterion : w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_coordinate_hypothesis_1 := by
  unfold w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.polynomial_coordinate_hypothesis_1
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.exists_arithmetic_progression_log_approximation hm hX
  rw [w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.derivation_product_abs, w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.arithmetic_derivation_pow hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.log_height_neg]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
