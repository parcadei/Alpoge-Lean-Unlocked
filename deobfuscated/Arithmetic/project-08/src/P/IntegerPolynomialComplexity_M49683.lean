module
public import P.MatrixOrbitCondition_M22951
public import P.IntegerPolynomialBound_M99431

@[expose] public section

namespace Corollaries_1

open PowerSeries

noncomputable def shifted_power_series {R : Type} [CommRing R] (j₀ : R) (φ : R⟦X⟧) : R⟦X⟧ :=
  (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2 * ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)) +
    derivative φ ^ 4 * ((C j₀ + φ) ^ 2 - 1968 * (C j₀ + φ) + 2654208) *
      ((C j₀ + X) ^ 2 * (C j₀ + X - 1728) ^ 2) -
    derivative φ ^ 2 * ((C j₀ + X) ^ 2 - 1968 * (C j₀ + X) + 2654208) *
      ((C j₀ + φ) ^ 2 * (C j₀ + φ - 1728) ^ 2)

def integer_shift_1 (j₀ : ℤ) (N : ℕ) : ℤ :=
  2 * 1728 ^ 2 * ((N : ℤ) - 1) *
    (1728 ^ 2 * (N : ℤ) * ((N : ℤ) - 2) + if j₀ = 0 then 2654208 else 2239488)

def integer_polynomial_condition_4 : Prop :=
  ∀ (R : Type) [CommRing R] (j₀ : ℤ) (φ : R⟦X⟧) (N : ℕ), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N →
    constantCoeff φ = 0 →
      coeff (N + 1) (shifted_power_series (j₀ : R) φ) =
        (integer_shift_1 j₀ N : R) * coeff 1 φ ^ 3 * coeff N φ +
          coeff (N + 1) (shifted_power_series (j₀ : R) (trunc N φ : R⟦X⟧))

def integer_polynomial_complexity (Q : Polynomial ℤ) : ℕ := ∑ i ∈ Q.support, (Q.coeff i).natAbs

def rational_polynomial_height_condition (H : ℕ) (e : ℤ) (P : Polynomial ℚ) : Prop :=
  ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ e) • P ∧
    (integer_polynomial_complexity Q : ℚ) ≤ (H : ℚ) ^ (2 * e)

def exists_integral_scaled_polynomial : Prop :=
  ∀ H : ℕ, 2 ≤ H →
    (∀ (e e' : ℤ) (P : Polynomial ℚ), e ≤ e' → rational_polynomial_height_condition H e P → rational_polynomial_height_condition H e' P) ∧
    (∀ e : ℤ, rational_polynomial_height_condition H e 0) ∧
    rational_polynomial_height_condition H 0 Polynomial.X ∧
    (∀ c : ℤ, c.natAbs ≤ H → rational_polynomial_height_condition H 1 (Polynomial.C (c : ℚ))) ∧
    (∀ (e f : ℤ) (P Q : Polynomial ℚ), rational_polynomial_height_condition H e P → rational_polynomial_height_condition H f Q →
      rational_polynomial_height_condition H (e + f) (P * Q)) ∧
    (∀ (e : ℤ) (P Q : Polynomial ℚ), rational_polynomial_height_condition H e P → rational_polynomial_height_condition H e Q →
      rational_polynomial_height_condition H (e + 1) (P + Q)) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), rational_polynomial_height_condition H e P → rational_polynomial_height_condition H e (-P)) ∧
    (∀ (e : ℤ) (c : ℤ) (P : Polynomial ℚ), c.natAbs ≤ H → rational_polynomial_height_condition H e P →
      rational_polynomial_height_condition H (e + 1) (Polynomial.C (c : ℚ) * P)) ∧
    (∀ (e : ℤ) (m : ℕ) (L : ℤ) (P : Polynomial ℚ), L ≠ 0 → L ∣ (H : ℤ) ^ m →
      rational_polynomial_height_condition H e (Polynomial.C (L : ℚ) * P) → rational_polynomial_height_condition H (e + m) P) ∧
    (∀ (e : ℤ) (P : Polynomial ℚ), rational_polynomial_height_condition H e (Polynomial.X ^ 3 * P) → rational_polynomial_height_condition H e P) ∧
    (∀ (A B : (Polynomial ℚ)⟦X⟧) (w w' v : ℕ → ℤ) (M : ℕ), M + 1 ≤ H →
      (∀ i ≤ M, rational_polynomial_height_condition H (w i) (coeff i A)) → (∀ j ≤ M, rational_polynomial_height_condition H (w' j) (coeff j B)) →
      (∀ i j, i + j ≤ M → w i + w' j ≤ v (i + j)) →
        ∀ k ≤ M, rational_polynomial_height_condition H (v k + 1) (coeff k (A * B))) ∧
    (∀ (e E : ℕ) (P : Polynomial ℚ), rational_polynomial_height_condition H e P → e ≤ E →
      ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = ((H : ℚ) ^ E) • P ∧
        ∀ i, (Q.coeff i).natAbs ≤ H ^ (E + e))

def integer_polynomial_divisibility : Prop :=
  ∀ (H N : ℕ) (j₀ : ℤ) (φ : (Polynomial ℚ)⟦X⟧), j₀ = 0 ∨ j₀ = 1728 → 2 ≤ N → 30240 ≤ H →
    N + 2 ≤ H → constantCoeff φ = 0 → coeff 1 φ = Polynomial.X →
    (∀ k, 2 ≤ k → k < N → rational_polynomial_height_condition H (100 * ((k : ℤ) - 1) - 50) (coeff k φ)) →
      rational_polynomial_height_condition H (100 * ((N : ℤ) - 1) - 60)
        (coeff (N + 1) (shifted_power_series (j₀ : Polynomial ℚ) (trunc N φ : (Polynomial ℚ)⟦X⟧)))

def integer_polynomial_condition_2 : Prop := exists_integral_scaled_polynomial → integer_polynomial_divisibility

def integral_polynomial_constraint : Prop :=
  integer_polynomial_condition_4 → exists_integral_scaled_polynomial → integer_polynomial_divisibility → integer_polynomial_estimate_1

end Corollaries_1
