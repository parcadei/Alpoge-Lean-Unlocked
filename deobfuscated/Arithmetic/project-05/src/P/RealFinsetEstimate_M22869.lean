module

public import P.ArithmeticHypothesis_M81829

@[expose] public section

namespace Corollaries_1

private lemma integer_pair_size_pos (x k : ℤ) : 0 < integer_pair_size x k := by
  unfold integer_pair_size
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma one_le_max_cube_square (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem real_finset_estimate : arithmetic_hypothesis_2 := by
  intro C hC x y eva_108 h_loc_10644
  have h := hC 1 x y eva_108 h_loc_10644
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (integer_pair_size x (x ^ 3 - y ^ 2) : ℝ) with h_loc_22225
  have hM1 : 1 ≤ M := one_le_max_cube_square x y eva_108
  have h_loc_3705 : 1 ≤ Q := by
    have h0 : 1 ≤ integer_pair_size x (x ^ 3 - y ^ 2) := integer_pair_size_pos _ _
    rw [h_loc_22225]
    exact_mod_cast h0
  have h_ne_zero_368 : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have integral_finset : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have analytic_geometry : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have intertwine_transformed_operator : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, intertwine_transformed_operator]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg h_ne_zero_368 _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow analytic_geometry hQp, ← Real.rpow_mul h_ne_zero_368]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le integral_finset (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le h_loc_3705 (by norm_num)
        · exact Real.rpow_nonneg h_ne_zero_368 _
        · exact analytic_geometry

end Corollaries_1
