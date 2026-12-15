import P.SpecializedRootHeightBound_M67267

namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition

namespace finite_box_card_lt

theorem bivariate_degree_succ_le (r n : ℕ) (hn : 1 ≤ n) :
    bivariate_degree r n + 1 ≤ (r + 1) * n * (succ_mul_pow_self r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold bivariate_degree
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem degree_product_le_arithmetic_bound (r n : ℕ) (hn : 1 ≤ n) :
    (bivariate_degree r n + 1) ^ r ≤ succ_mul_pow_self r n * (succ_mul_pow_self r n + 1) ^ r := by
  calc (bivariate_degree r n + 1) ^ r ≤ ((r + 1) * n * (succ_mul_pow_self r n + 1)) ^ r :=
        Nat.pow_le_pow_left (bivariate_degree_succ_le r n hn) r
    _ = succ_mul_pow_self r n * (succ_mul_pow_self r n + 1) ^ r := by rw [mul_pow]; rfl

end finite_box_card_lt

theorem number_field_pair_height_1 : finite_box_card_lt := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (bivariate_degree r n + 1) ^ r ≤ succ_mul_pow_self r n * (succ_mul_pow_self r n + 1) ^ r :=
        finite_box_card_lt.degree_product_le_arithmetic_bound r n hn
    _ < (succ_mul_pow_self r n + 1) * (succ_mul_pow_self r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (succ_mul_pow_self r n + 1) ^ r * (succ_mul_pow_self r n + 1) := Nat.mul_comm _ _

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
