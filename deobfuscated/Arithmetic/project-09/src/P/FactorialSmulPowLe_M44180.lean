import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition

namespace local_absolute_value_of_det_bound

theorem factorial_smul_pow_le {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem one_le_scale_mul_pow {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (arithmetic_polynomial_degree_bound_1 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ arithmetic_polynomial_degree_bound_1 n := by
    have : 1 ≤ arithmetic_polynomial_degree_bound_1 n := by
      unfold arithmetic_polynomial_degree_bound_1
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end local_absolute_value_of_det_bound

open local_absolute_value_of_det_bound in
theorem absolute_value_growth_condition_12 : local_absolute_value_of_det_bound := by
  intro h_loc_14268 h_arg_11886 h_arg_1692 F _ v r n f j B hn hB exists_weighted_homogeneous_monic_relation hcoeff m exists_complementary_rank_minor exists_independent_test_columns hm
  have hA : (1 : ℝ) ≤ (arithmetic_polynomial_degree_bound_1 n : ℝ) * B ^ n := one_le_scale_mul_pow hn hB
  refine ⟨?_, fun hna h_loc_5654 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((arithmetic_polynomial_degree_bound_1 n : ℝ) * B ^ n)) ^ (r * succ_mul_pow_self r n) with h_arg_1444
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have h_loc_576 : ∀ i k, v ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns i k) ≤ x :=
      fun i k => h_loc_14268 F v r n f j _ hA exists_weighted_homogeneous_monic_relation hcoeff _ _
    have dif_105 := Matrix.det_le h_loc_576
    rw [Fintype.card_fin] at dif_105
    refine dif_105.trans ((factorial_smul_pow_le hx hm).trans (le_of_eq ?_))
    simp only [h_arg_1444, absolute_value_count_bound, scaled_arithmetic_coordinate_count]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * succ_mul_pow_self r n) with h_arg_2900
    have h_le_952 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ h_le_952
    have h_loc_576 : ∀ i k, v ((mv_polynomial_coefficient_matrix f j (succ_mul_pow_self r n) (bivariate_degree r n)).submatrix exists_complementary_rank_minor exists_independent_test_columns i k) ≤ y :=
      fun i k => h_arg_11886 F v r n f j _ hna h_le_952 h_loc_5654 _ _
    refine (h_arg_1692 F v m _ y hna hy h_loc_576).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [h_arg_2900, scaled_arithmetic_coordinate_count, ← pow_mul]
    ring_nf

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
