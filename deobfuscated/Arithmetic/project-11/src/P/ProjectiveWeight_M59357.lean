import P.Core_M74642

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

private lemma log_index_bounds (j : ℕ) (hj : 2 ≤ j) : 4 ≤ log_index j ∧ 86 * j + 11 ≤ 11 *
    (2 * log_index j + 5) := by
  unfold log_index
  omega

private lemma integer_interval_of_derivative_bound (j : ℕ) (hj : 2 ≤ j) : 16 ≤ depth j :=
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ log_index j := Nat.pow_le_pow_right (by norm_num) (log_index_bounds j hj).1

private lemma fiber_growth_le_size (j : ℕ) : (fiber_count_rigidity j + 2) ^ 3 * (growth_index_2 j + 1) ≤ size j := by
  unfold size cubic_place_bound
  omega

theorem projective_weight : parameter_size_condition_1 := by
  intro j hj
  have hL := (log_index_bounds j hj).2
  have hm := integer_interval_of_derivative_bound j hj
  have log_height_le_of_size_bound := fiber_growth_le_size j
  have hs : 289 ≤ (depth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BoundedSpecialization growth_index_2 logarithmic_index exists_adjoin_coeffs_of_valuation_cover fiber_count_rigidity
    generalize (depth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * log_index j + 5 = t at hL ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold exists_adjoin_coeffs_of_valuation_cover
    omega
  · have hr : 3 * fiber_count_rigidity j + 5 ≤ (fiber_count_rigidity j + 2) ^ 3 := by
      generalize fiber_count_rigidity j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have : (fiber_count_rigidity j + 2) ^ 3 ≤ (fiber_count_rigidity j + 2) ^ 3 * (growth_index_2 j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : depth j + 1 ≤ growth_index_2 j + 1 := by
      unfold growth_index_2 exists_adjoin_coeffs_of_valuation_cover
      nlinarith
    have : growth_index_2 j + 1 ≤ (fiber_count_rigidity j + 2) ^ 3 * (growth_index_2 j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
