import P.PowerTowerLeAckFour_M98170

namespace w_arith.AbelianHeights_1

open RealPolynomialCoordinates

private lemma inverse_power_sum_le_dyadic (g E : ℕ) (c D : ℝ) (hc : 1 / (2 : ℝ) ^ E ≤ c)
    (hD : D ≤ 3 ^ g) :
    (6 * g + 4) / c ^ 2 + (6 * D + 1) / c ^ 4 ≤
      (((6 * g + 4) * (2 ^ E) ^ 2 + (6 * 3 ^ g + 1) * (2 ^ E) ^ 4 : ℕ) : ℝ) := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have ht : 1 / c ≤ 2 ^ E := by
    rw [one_div_le hc0 (by positivity)]
    exact hc
  have exc_101 : 0 ≤ 1 / c := by positivity
  have h2 : (1 / c) ^ 2 ≤ ((2 : ℝ) ^ E) ^ 2 := pow_le_pow_left₀ exc_101 ht 2
  have h4 : (1 / c) ^ 4 ≤ ((2 : ℝ) ^ E) ^ 4 := pow_le_pow_left₀ exc_101 ht 4
  have hD' : 6 * D + 1 ≤ 6 * (3 : ℝ) ^ g + 1 := by linarith
  rw [div_eq_mul_one_div (6 * (g : ℝ) + 4), div_eq_mul_one_div (6 * D + 1), ← one_div_pow,
    ← one_div_pow]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
    (mul_le_mul hD' h4 (by positivity) (by positivity))

private lemma dyadic_sum_le_pow_two (g : ℕ) :
    (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 ≤
      2 ^ (8 * g * g + 6 * g + 8) := by
  set P := 2 ^ (2 * g * g + g + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have h_le_4459 : P ^ 2 ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  have h2g : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3g : 3 ^ g ≤ 2 ^ (2 * g) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) g
  have hQ : 1 ≤ 2 ^ (2 * g) * P ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have height_bound_prod : 2 ^ (8 * g * g + 6 * g + 8) = 16 * (2 ^ (2 * g) * P ^ 4) := by
    rw [hP]
    ring
  rw [height_bound_prod]
  have e1 : (6 * g + 4) * P ^ 2 ≤ (8 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul (by omega) h_le_4459
  have e2 : (6 * 3 ^ g + 1) * P ^ 4 ≤ (7 * 2 ^ (2 * g)) * P ^ 4 :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

private lemma four_mul_add_four_le_pow_two (g : ℕ) : 4 * g + 4 ≤ 2 ^ (g + 2) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma quadratic_le_power_of_two (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ (4 * g + 4) := by
  induction g with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (4 * (n + 1) + 4) = 16 * 2 ^ (4 * n + 4) := by ring
    rw [h]
    nlinarith

private lemma uni_113 (g : ℕ) : 8 * g * g + 6 * g + 8 ≤ 2 ^ 2 ^ (g + 2) :=
  (quadratic_le_power_of_two g).trans
    (Nat.pow_le_pow_right (by norm_num) (four_mul_add_four_le_pow_two g))

theorem exponential_dimension_bound : complex_matrix_dimension_growth_bound := by
  intro h_arg_10043 h_arg_2371 h_le_2347 g
  have hceil : ⌈(6 * (g : ℝ) + 4) / genus_real_bound g ^ 2 +
      (6 * MatrixIndependence.matrix_norm_constant g + 1) / genus_real_bound g ^ 4⌉₊ ≤
      (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 :=
    Nat.ceil_le.mpr (inverse_power_sum_le_dyadic g _ _ _ (h_le_2347 g) (h_arg_2371 g))
  have h_le_893 : 2 ^ (8 * g * g + 6 * g + 8) ≤ 2 ^ 2 ^ 2 ^ (g + 2) :=
    Nat.pow_le_pow_right (by norm_num) (uni_113 g)
  unfold complex_matrix_dimension MatrixIndependence.unimodular_lift_bound_2 ack_add_five
  calc _ ≤ (6 * g + 4) * (2 ^ (2 * g * g + g + 1)) ^ 2 +
        (6 * 3 ^ g + 1) * (2 ^ (2 * g * g + g + 1)) ^ 4 + 1 := by omega
    _ ≤ 2 ^ (8 * g * g + 6 * g + 8) := dyadic_sum_le_pow_two g
    _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) := h_le_893
    _ ≤ ack 4 (g + 5) := h_arg_10043 g

end w_arith.AbelianHeights_1

