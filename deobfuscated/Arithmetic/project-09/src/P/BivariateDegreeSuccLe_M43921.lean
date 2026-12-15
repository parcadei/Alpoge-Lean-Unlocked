import P.SpecializedRootHeightBound_M67267

namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition

private theorem arithmetic_size_bound_le_pow {r n : ℕ} (h : r + 1 ≤ n) : succ_mul_pow_self r n ≤ (n + 2) ^ (2 * n) := by
  unfold succ_mul_pow_self
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  calc ((r + 1) * n) ^ r ≤ ((n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hb r
    _ ≤ ((n + 2) ^ 2) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ (2 * n) := by rw [← pow_mul]

private theorem bivariate_degree_succ_le {r n : ℕ} (h : r + 1 ≤ n) : bivariate_degree r n + 1 ≤ (n + 2) ^ (2 * n + 3) := by
  unfold bivariate_degree
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  have hX : 1 ≤ (n + 2) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
  calc (r + 1) * n * succ_mul_pow_self r n + 1 ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * n) + 1 := by
        gcongr
        exact arithmetic_size_bound_le_pow h
    _ = (n + 2) ^ (2 * n + 2) + 1 := by rw [← pow_add]; ring_nf
    _ ≤ (n + 2) ^ (2 * n + 2) * (n + 2) := by nlinarith
    _ = (n + 2) ^ (2 * n + 3) := by rw [← pow_succ]

private theorem right_coordinate_count_le_pow {r n : ℕ} (h : r + 1 ≤ n) : right_coordinate_count r n ≤ (n + 2) ^ ((2 * n + 3) * n) := by
  unfold right_coordinate_count
  calc (bivariate_degree r n + 1) ^ r ≤ ((n + 2) ^ (2 * n + 3)) ^ r := Nat.pow_le_pow_left (bivariate_degree_succ_le h) r
    _ ≤ ((n + 2) ^ (2 * n + 3)) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ ((2 * n + 3) * n) := by rw [← pow_mul]

theorem natural_absolute_value_condition : number_field_absolute_value_bound_46 := by
  intro n r _ h
  have hD := arithmetic_size_bound_le_pow h
  have hM := bivariate_degree_succ_le h
  have hR := right_coordinate_count_le_pow h
  have hr : r ≤ n + 2 := by omega
  have hn : n ≤ n + 2 := by omega
  have hN : 1 ≤ n + 2 := by omega
  unfold fiber_polynomial_size_bound
  constructor
  · unfold scaled_arithmetic_coordinate_count
    calc r * (n * r * succ_mul_pow_self r n * right_coordinate_count r n)
        ≤ (n + 2) * ((n + 2) * (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n)) := by
          gcongr
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 3) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)
  · have h2 : 2 * n * (n + 1) ≤ (n + 2) ^ 3 :=
      calc 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
        _ = (n + 2) ^ 3 := by ring
    have hX : 1 ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := Nat.one_le_pow _ _ (by omega)
    have pol_110 : right_coordinate_count r n * (r * (bivariate_degree r n + 1)) ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc right_coordinate_count r n * (r * (bivariate_degree r n + 1))
          ≤ (n + 2) ^ ((2 * n + 3) * n) * ((n + 2) * (n + 2) ^ (2 * n + 3)) := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    have polynomial_relation_iff : r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1)) ≤
        (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1))
          ≤ (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n) * (n + 2) ^ 3 := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    calc r * (right_coordinate_count r n * (r * (bivariate_degree r n + 1)) + r * succ_mul_pow_self r n * right_coordinate_count r n * (2 * n * (n + 1)) + 1)
        ≤ (n + 2) * ((n + 2) * (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4)) := by
          gcongr
          nlinarith
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 6) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
