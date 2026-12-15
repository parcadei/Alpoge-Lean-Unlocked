module
public import P.ComputableCardinalityBound_M46566

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

namespace finite_check_correct

theorem radical_pow_le_base {m N : ℕ} (hm : 0 < m) (hN : N ≠ 0) : naturalRadical_1 (m ^ N) ≤ m := by
  unfold naturalRadical_1
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem primitive_power_sum_condition {κ C N A B A' B' : ℕ} (h : primitive_zero_sum_radical_bound_1 4 κ C) (hN : N ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (hsum : A ^ N + B ^ N = A' ^ N + B' ^ N)
    (hg : Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1)
    (wed_100 : integer_exponent_condition ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N])
    (i : Fin 4) : (![A, B, A', B'] i) ^ N ≤ C * (A * B * A' * B') ^ κ := by
  have vec_zero : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 0 = (A : ℤ) ^ N := rfl
  have h_loc_6812 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 1 = (B : ℤ) ^ N := rfl
  have uniform_pair_to_vector : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 2 = -(A' : ℤ) ^ N :=
    rfl
  have predicate_fin_three : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 3 =
      -(B' : ℤ) ^ N := rfl
  have hz : ∑ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j = 0 := by
    rw [Fin.sum_univ_four, vec_zero, h_loc_6812, uniform_pair_to_vector, predicate_fin_three]
    have : ((A ^ N + B ^ N : ℕ) : ℤ) = ((A' ^ N + B' ^ N : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    linarith
  have height_bound_prod : (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs =
      (A * B * A' * B') ^ N := by
    rw [Fin.prod_univ_four, vec_zero, h_loc_6812, uniform_pair_to_vector, predicate_fin_three]
    have : (A : ℤ) ^ N * (B : ℤ) ^ N * -(A' : ℤ) ^ N * -(B' : ℤ) ^ N =
        ((A * B * A' * B' : ℕ) : ℤ) ^ N := by
      push_cast; ring
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hP : 0 < A * B * A' * B' := by positivity
  have h_loc_1568 : (naturalRadical_1 (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs
      : ℝ) ≤ (A * B * A' * B' : ℕ) := by
    rw [height_bound_prod]; exact_mod_cast radical_pow_le_base hP hN
  have hi := h _ hz hg wed_100 i
  rw [Real.rpow_natCast] at hi
  have hle : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| ≤
      (C : ℝ) * ((A * B * A' * B' : ℕ) : ℝ) ^ κ :=
    hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h_loc_1568 κ)
      (Nat.cast_nonneg _))
  have hc : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| =
      ((![A, B, A', B'] i) ^ N : ℕ) := by
    fin_cases i <;> simp [abs_pow]
  rw [hc] at hle
  exact_mod_cast hle

end finite_check_correct

open finite_check_correct in
theorem finite_check_is_correct : finite_check_correct := by
  intro κ C h N A B A' B' hA hB hA' hB' h_mem_503 hsum hg wed_100 h_le_6503
  have hN : N ≠ 0 := by omega
  have hb := primitive_power_sum_condition h hN hA hB hA' hB' hsum hg wed_100
  set M := max (max A B) (max A' B') with h_arg_5284
  have h_mem_1466 : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_2943 : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_5743 : A' ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_5894 : B' ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMN : M ^ N ≤ C * (A * B * A' * B') ^ κ := by
    rcases max_choice (max A B) (max A' B') with h1 | h1 <;> rw [h_arg_5284, h1]
    · rcases max_choice A B with h2 | h2 <;> rw [h2]
      · exact hb 0
      · exact hb 1
    · rcases max_choice A' B' with h2 | h2 <;> rw [h2]
      · exact hb 2
      · exact hb 3
  have hP : A * B * A' * B' ≤ M ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h_mem_1466 h_le_2943) h_le_5743) h_le_5894
    simpa [pow_succ, mul_assoc] using this
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : A = A' := by omega
    exact h_mem_503 this
  have h_loc_10984 : M ^ N ≤ C * M ^ (4 * κ) := by
    calc M ^ N ≤ C * (A * B * A' * B') ^ κ := hMN
      _ ≤ C * (M ^ 4) ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP κ)
      _ = C * M ^ (4 * κ) := by rw [← pow_mul]
  have hsplit : M ^ N = M ^ (4 * κ) * M ^ (N - 4 * κ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < M ^ (4 * κ) := by positivity
  have hle : M ^ (N - 4 * κ) ≤ C := by
    rw [hsplit, mul_comm C] at h_loc_10984
    exact Nat.le_of_mul_le_mul_left h_loc_10984 hpos
  have h2 : 2 ^ (C + 1) ≤ M ^ (N - 4 * κ) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM2 _)
  have hC : C < 2 ^ (C + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  omega

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
