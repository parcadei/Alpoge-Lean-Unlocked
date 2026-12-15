import P.PolynomialHeightBound_M87940

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open D E

private theorem curve_size_le_quartic {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) : Curves_1.augmented_bidegree_bound a N ≤ 110 *
    (a ^ 2 * N ^ 4) := by
  unfold Curves_1.augmented_bidegree_bound Curves_1.bidegree_bound Curves_1.polynomial_size_bound_1
  have hs : 2 * a * (N - 1) ≤ 2 * a * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)
  have hA : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have h1 : 2 * (a ^ 2 * N ^ 3) ≤ a ^ 2 * N ^ 4 :=
    calc 2 * (a ^ 2 * N ^ 3) ≤ N * (a ^ 2 * N ^ 3) := Nat.mul_le_mul_right _ hN
      _ = a ^ 2 * N ^ 4 := by ring
  have hN2 : 4 ≤ N ^ 2 := by nlinarith
  have h2 : 4 * (a * N ^ 2) ≤ a ^ 2 * N ^ 4 :=
    calc 4 * (a * N ^ 2) ≤ N ^ 2 * (a ^ 2 * N ^ 2) := Nat.mul_le_mul hN2 (Nat.mul_le_mul_right _ hA)
      _ = a ^ 2 * N ^ 4 := by ring
  have h3 : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero N)
  have h4 : 1 ≤ a * N ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

private theorem curve_degree_bound_le_fourth_pow {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    100 * (Curves_1.polynomial_size_bound_by_degree a N d + 2) ≤ (15 * a * N * d) ^ 4 := by
  have hP := curve_size_le_quartic ha hN
  unfold Curves_1.polynomial_size_bound_by_degree
  have e1 : 2 * (d + 1) * Curves_1.augmented_bidegree_bound a N ≤ 4 * d * (110 * (a ^ 2 * N ^ 4)) :=
      Nat.mul_le_mul (by omega) hP
  have e2 : 1 ≤ d * (a ^ 2 * N ^ 4) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have spe_100 : d * (a ^ 2 * N ^ 4) ≤ d ^ 4 * (a ^ 4 * N ^ 4) :=
    Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by norm_num)))
  nlinarith

private theorem pairing_degree_le_pow (k : ℕ) : ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k ≤ 5120 * (k + 2) ^ 9 := by
  unfold ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds ArithmeticCoefficients.homogeneous_extension_degree_bound
      ArithmeticCoefficients.fueter_polya_degree_bound_2 ArithmeticCoefficients.pairing_degree_bound
  have h1 : (k + 1) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (k + 2) ^ 5 ≤ (k + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (k + 1) ^ 3 ≤ (k + 2) ^ 7 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 32 * (k + 1) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3)
      ≤ 32 * (k + 2) ^ 2 * (128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 7 +
          16 * (k + 2) ^ 7) := by
        gcongr
    _ = 5120 * (k + 2) ^ 9 := by ring

private theorem linear_le_pairing_degree (k : ℕ) : 512 * (k + 1) ≤ ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := by
  unfold ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds ArithmeticCoefficients.homogeneous_extension_degree_bound
      ArithmeticCoefficients.fueter_polya_degree_bound_2 ArithmeticCoefficients.pairing_degree_bound
  have h1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h2 : 16 ≤ 128 * (k + 2) ^ 2 * (k + 2) ^ 5 + 16 * (k + 2) ^ 5 + 16 * (k + 1) ^ 3 := by
    have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  calc 512 * (k + 1) ≤ 32 * (k + 1) ^ 2 * 16 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem theta_table_size : finite_log_bound := by
  intro a N d ha hN hd
  have hk := curve_degree_bound_le_fourth_pow ha hN hd
  have h5 := five_mul_degree_le_size_bound a N d
  unfold polynomial_height_bound
  have hs := pairing_degree_le_pow (Curves_1.polynomial_size_bound_by_degree a N d)
  have hl := linear_le_pairing_degree (Curves_1.polynomial_size_bound_by_degree a N d)
  generalize ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (Curves_1.polynomial_size_bound_by_degree a N d) = s at hs hl ⊢
  generalize Curves_1.polynomial_size_bound_by_degree a N d = k at hk h5 hs hl
  generalize 15 * a * N * d = X at hk ⊢
  have hX : 10 * s ≤ X ^ 36 := by
    have e : (100 * (k + 2)) ^ 9 ≤ (X ^ 4) ^ 9 := Nat.pow_le_pow_left hk 9
    calc 10 * s ≤ 10 * (5120 * (k + 2) ^ 9) := Nat.mul_le_mul_left _ hs
      _ = 51200 * (k + 2) ^ 9 := by ring
      _ ≤ 100 ^ 9 * (k + 2) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)
      _ = (100 * (k + 2)) ^ 9 := by ring
      _ ≤ (X ^ 4) ^ 9 := e
      _ = X ^ 36 := by ring
  have hs1 : 1 ≤ s := by omega
  have h_loc_9582 : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) s
  unfold polynomial_lifting_property.polynomial_degree_bound_12
  refine ⟨by omega, by omega, ?_⟩
  have e : (10 * s) ^ 8 ≤ (X ^ 36) ^ 8 := Nat.pow_le_pow_left hX 8
  calc 2 * (1000 * s ^ 8) + 2 ≤ 10 ^ 8 * s ^ 8 := by omega
    _ = (10 * s) ^ 8 := by ring
    _ ≤ (X ^ 36) ^ 8 := e
    _ = X ^ 288 := by ring

end ExplicitBounds_1.ArithmeticCoordinates
