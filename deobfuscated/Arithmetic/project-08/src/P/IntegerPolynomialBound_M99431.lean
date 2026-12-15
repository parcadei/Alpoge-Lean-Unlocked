module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open PowerSeries

def integer_polynomial_bound_1 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ p : ℕ → Polynomial ℚ, (∀ n, (p n).natDegree ≤ n) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (matrix_orbit_condition (j₀ : K) u φ ↔ ∀ n, coeff n φ = Polynomial.aeval u (p n))

def integer_polynomial_estimate_1 : Prop :=
  ∀ (j₀ : ℤ) (p : ℕ → Polynomial ℚ), j₀ = 0 ∨ j₀ = 1728 → (∀ n, (p n).natDegree ≤ n) →
    (∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      matrix_orbit_condition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n))) →
    ∀ n, ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) =
        (((6 * (3 * n + 1).factorial : ℕ) : ℚ) ^ (100 * n)) • p n ∧
      ∀ i, (Q.coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)

def integral_polynomial_property_2 : Prop := integer_polynomial_bound_1 → integer_polynomial_estimate_1 → matrix_orbit_elliptic_reduction_condition

end Corollaries_1
