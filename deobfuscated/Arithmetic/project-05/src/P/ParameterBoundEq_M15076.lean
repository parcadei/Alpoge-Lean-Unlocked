import P.FourthPowerBound_M42110

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

namespace fourth_power_bound_1

theorem cubic_add_one_le_two_pow {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem parameter_bound_eq (q t : ℕ) : degree_growth_parameter_bound_1 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [degree_growth_parameter_bound_1, six_mul_shifted_parameter_product, ValuationOperatorBounds.polynomial_size_bound_add_three, ValuationOperatorBounds.polynomial_size_bound_8, ValuationOperatorBounds.add_four, ValuationOperatorBounds.polynomial_degree_growth_bound_1]
  ring

theorem degree_growth_bound_spec (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    marked_ideal_order q t ≤ degree_growth_bound_2 d q t ∧ 20 ≤ degree_growth_bound_2 d q t := by
  have hl := parameter_bound_eq q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [marked_ideal_order, degree_growth_bound_2, hl]
  omega

end fourth_power_bound_1

theorem fourth_power_bound_holds : fourth_power_bound_1 := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := fourth_power_bound_1.degree_growth_bound_spec d t hq
  set y := degree_growth_bound_2 d q t with h_arg_2900
  have hd : d ≤ y := by simp only [h_arg_2900, degree_growth_bound_2]; omega
  have hm' : degree_growth_bound_5 q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have h_loc_2947 := fourth_power_bound_1.cubic_add_one_le_two_pow hy
  have hsq : marked_ideal_order q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have height_bound_prod : (marked_ideal_order q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have h_loc_8965 : degree_parameter_bound d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have abv_100 : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [degree_parameter_bound]
    omega
  calc degree_parameter_bound d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left h_loc_8965 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
