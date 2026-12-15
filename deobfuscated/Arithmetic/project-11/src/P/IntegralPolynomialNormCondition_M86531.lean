import P.Value_M93817

noncomputable section

namespace ExplicitBounds_1.IntegralCoordinates_2

open NumberField

def integral_polynomial_norm_condition : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ)
    (y : L), IntegralPolynomialModel.height_one_prime_extension_condition w q → (∀ h, IntegralPolynomialModel.faltings_field_condition w h → h y = y) →
    ∃ n : ℤ, IntegralPolynomialModel.local_valuation_weight w q y = n

def integral_number_field_condition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ) (v : ℤ) (y y' : L),
    IntegralPolynomialModel.height_one_prime_extension_condition w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |IntegralPolynomialModel.local_valuation_weight w q y| ≤ padicValInt q v

def integral_height_condition_4 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ),
    IntegralPolynomialModel.height_one_prime_extension_condition w q →
    (∀ a : ℚ, a ≠ 0 → IntegralPolynomialModel.local_valuation_weight w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      IntegralPolynomialModel.local_valuation_weight w q (y * y') =
        IntegralPolynomialModel.local_valuation_weight w q y + IntegralPolynomialModel.local_valuation_weight w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ IntegralPolynomialModel.local_valuation_weight w q y) ∧
      (w.valuation L y = 1 ↔ IntegralPolynomialModel.local_valuation_weight w q y = 0)

def integrality_condition : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def integral_height_bound_2 : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (triple_iterate_le_of_ack_bound : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → triple_iterate_le_of_ack_bound q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = w_arith.derivation_finset_prod v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * w_arith.derivation_finset_prod v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = triple_iterate_le_of_ack_bound q

def integral_extension_bound_6 : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ w_arith.derivation_finset_prod v / A + w_arith.derivation_finset_prod E + δ ^ 2

end ExplicitBounds_1.IntegralCoordinates_2
