module
public import P.RealBoundOfPrimeEstimates_M25128

@[expose] public section

namespace w_arith.Roth_1

theorem real_growth_estimate : polynomial_lifting_condition_18 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * degree_growth_bound_6 d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have h_loc_23605 : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [degree_growth_bound_6]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have h_le_1217 : 26 ≤ ν := by rw [hν]; simp only [degree_growth_bound_6]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have det_eq_weight_two_minor : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have module_condition_of_valuation_and_aut : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have number_field_polynomial_4 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have double_block_equiv_1 : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have specialize_rename_eq_aeval : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right module_condition_of_valuation_and_aut (by positivity)
  have h_loc_1323 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have complex_derivative_eq : 3 ≤ A := by omega
  have valuation_test_element : d + 2 ≤ A := by omega
  have h_loc_3274 : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have h_le_4343 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_1774 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ complex_derivative_eq
  have h_le_1761 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_6419 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_loc_1907 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : level_elimination_degree_bound 2 d t = (level_degree_growth_bound 2 d t ^ 2 + 1) * (polynomial_elimination_degree_bound 2 d t + A ^ 8 + 1) + 2 * level_degree_growth_bound 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have h_loc_4624 : A ^ 8 + 1 ≤ level_elimination_degree_bound 2 d t := by
    have : polynomial_elimination_degree_bound 2 d t + A ^ 8 + 1 ≤ (level_degree_growth_bound 2 d t ^ 2 + 1) * (polynomial_elimination_degree_bound 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h_le_274 : (level_degree_growth_bound 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ level_elimination_degree_bound 2 d t := by
    have : (level_degree_growth_bound 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (level_degree_growth_bound 2 d t ^ 2 + 1) * (polynomial_elimination_degree_bound 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h_le_7162 : 2 * level_degree_growth_bound 2 d t ^ 2 + 7 ≤ level_elimination_degree_bound 2 d t := by omega
  have h_le_8375 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have h_loc_2831 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) valuation_test_element
    rw [← pow_two] at this; omega
  have h_loc_17394 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : level_degree_growth_bound 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have rea_104 : 2 ≤ level_degree_growth_bound 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have matrix_comparison_of_local_data : (0 : ℝ) < (level_elimination_degree_bound 2 d t : ℝ) := by exact_mod_cast (show 0 < level_elimination_degree_bound 2 d t by omega)
  have h_le_8537 : 4 * ((d : ℝ) + 2) / (level_elimination_degree_bound 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ level_elimination_degree_bound 2 d t by omega)) matrix_comparison_of_local_data.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_loc_23928 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [h_loc_23605]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have h_le_6071 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast h_le_1217
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ h_le_6071
  have weight_difference_bound : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (level_elimination_degree_bound 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have h_loc_20098 : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (level_degree_growth_bound 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans h_le_8375 (by omega), number_field_polynomial_4⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold effective_polynomial_estimate_1
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, h_le_7162, h_le_274,
    le_trans h_loc_17394 (by omega),
    rea_104, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast h_loc_20098
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast weight_difference_bound

end w_arith.Roth_1
