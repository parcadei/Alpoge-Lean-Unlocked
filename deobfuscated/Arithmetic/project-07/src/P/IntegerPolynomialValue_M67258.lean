module
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

def integer_polynomial_value_1 (a u v w : ℤ) : ℤ := a * (u ^ 2 + v ^ 2 + w ^ 2) + 2 * u * v * w

def prime_polynomial_condition_26 : Prop := ∀ a u v w : ℤ, 1 ≤ a → 3 * |u| ≤ a → 3 * |v| ≤ a → 3 * |w| ≤ a → (u, v, w) ≠ (0, 0, 0) →
  0 < integer_polynomial_value_1 a u v w ∧ integer_polynomial_value_1 a u v w < a ^ 3

def prime_polynomial_degree_condition_3 : Prop := ∀ a u v w : ℤ, 3 * |u| ≤ a → |v| ≤ |u| → |w| ≤ |u| → 2 * u ^ 2 ≤ |a * u + v * w|

def prime_polynomial_evaluation_condition : Prop := ∀ (a u v w : ℤ) (q j : ℕ), q.Prime → q ≠ 2 → 1 ≤ j →
  (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w)) →
  (q : ℤ) ^ j ∣ a * u + v * w → (q : ℤ) ^ j ∣ a * v + u * w → (q : ℤ) ^ j ∣ a * w + u * v →
    ((q : ℤ) ^ j ∣ u ∧ (q : ℤ) ^ j ∣ v ∧ (q : ℤ) ^ j ∣ w ∧ (q : ℤ) ∣ integer_polynomial_value_1 a u v w) ∨
    ((q : ℤ) ∣ a ∧ (((q : ℤ) ^ j ∣ u ∧ (q : ℤ) ^ j ∣ v) ∨ ((q : ℤ) ^ j ∣ u ∧ (q : ℤ) ^ j ∣ w) ∨
      ((q : ℤ) ^ j ∣ v ∧ (q : ℤ) ^ j ∣ w))) ∨
    (∃ ε : Fin 3 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ε 0 * ε 1 * ε 2 = -1 ∧ (q : ℤ) ^ j ∣ u - ε 0 * a ∧
      (q : ℤ) ^ j ∣ v - ε 1 * a ∧ (q : ℤ) ^ j ∣ w - ε 2 * a ∧ (q : ℤ) ^ j ∣ integer_polynomial_value_1 a u v w - a ^ 3)

def prime_polynomial_divisibility_condition_1 : Prop := ∀ (a u v w : ℤ) (j : ℕ), 1 ≤ j →
  (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v ∧ (p : ℤ) ∣ w)) →
  2 ^ j ∣ a * u + v * w → 2 ^ j ∣ a * v + u * w → 2 ^ j ∣ a * w + u * v →
    (2 ^ j ∣ u ∧ 2 ^ j ∣ v ∧ 2 ^ j ∣ w) ∨
    (2 ∣ a ∧ ((2 ^ j ∣ u ∧ 2 ^ j ∣ v) ∨ (2 ^ j ∣ u ∧ 2 ^ j ∣ w) ∨ (2 ^ j ∣ v ∧ 2 ^ j ∣ w))) ∨
    ((2 ^ (j - 1) ∣ u - a ∨ 2 ^ (j - 1) ∣ u + a) ∧ (2 ^ (j - 1) ∣ v - a ∨ 2 ^ (j - 1) ∣ v + a) ∧
      (2 ^ (j - 1) ∣ w - a ∨ 2 ^ (j - 1) ∣ w + a))

def prime_polynomial_bound_condition : Prop := ∀ (a m : ℤ) (p : Fin 3 → Polynomial ℚ), 1 ≤ a → (∃ i, 0 < (p i).natDegree) →
  (a : Polynomial ℚ) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) + 2 * p 0 * p 1 * p 2 = (m : Polynomial ℚ) →
    ¬ ∀ i, 3 * |(p i).eval 0| ≤ (a : ℚ)

end w_arith.PolynomialMeasure_10.PrimeAverages_1
