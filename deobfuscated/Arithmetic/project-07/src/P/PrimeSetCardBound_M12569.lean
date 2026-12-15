module
public import P.NumberFieldAbsoluteValueComparison_M76883
public import P.IntegerPolynomialValue_M67258
public import P.IterationBound_M86982

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

def prime_set_card_bound (K : ℕ → ℕ) : Prop := ∀ n s : ℕ, 1 ≤ s → ∀ (m : ℤ) (T : Finset (Fin 3 → ℤ)),
  (∀ y ∈ T, (∀ i, 3 * |y i| ≤ s) ∧ integer_polynomial_value_1 s (y 0) (y 1) (y 2) = m ∧
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s ∧ ∀ i, (p : ℤ) ∣ y i)) →
      (T.card : ℝ) ≤ K n * (s : ℝ) ^ (1 / (n + 1) : ℝ)

def measure_bound_of_prime_card_bound : Prop := ∀ K : ℕ → ℕ, prime_set_card_bound K →
  finite_measure_bound_1 fun n => 8 * iteration_bound n * K (2 * n + 1)

end w_arith.PolynomialMeasure_10.PrimeAverages_1
