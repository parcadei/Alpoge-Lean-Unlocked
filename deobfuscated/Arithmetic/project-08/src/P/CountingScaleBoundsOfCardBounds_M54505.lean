import P.PolynomialSizeBounds_M20063
import P.LogBoundOfPlaceEstimates_M08044

namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4

@[reducible] def polynomial_size_bounds_1 (a : ℕ) : Pol_100 where
  sz := triple_place_condition.log_card_bound a
  exi_138 k := by
    have h : (2 * k + 2) ^ 8 ≤ triple_place_condition.log_card_bound a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  eq_zero_of_grid_vanishing d n M := min (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (fueter_polya_parameter_bound d n M)
  uniform_power_bound _ _ _ := min_le_right _ _

def counting_scale_bounds_of_card_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @CountingScaleBounds (polynomial_size_bounds_1 a) ι κ φ _ _ _ n s k

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
