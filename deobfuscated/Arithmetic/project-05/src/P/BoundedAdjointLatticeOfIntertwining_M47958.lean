module
public import P.SieveCountBound_M28414

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def avoids_prime_squares_on_units (f : ℤ[X]) : Prop := ∀ l : ℕ, l.Prime → ∃ a : ℤ, ¬ (l : ℤ) ∣ a ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval a

def primorial_sq (z : ℕ) : ℕ := primorial z ^ 2

def bounded_adjoint_lattice_of_intertwining (f : ℤ[X]) (z : ℕ) : Finset ℕ :=
  {a ∈ Finset.range (primorial_sq z) |
    (a : ℕ).Coprime (primorial_sq z) ∧ ∀ l ∈ Finset.range (z + 1), l.Prime → ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}

def prime_log_sum_in_progression_bound : Prop :=
  ∀ (q : ℕ) (a : ℤ) (X : ℕ), 1 ≤ q →
    ∑ p ∈ Finset.range (X + 1) with ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ a [ZMOD q]), Real.log p ≤ ((X : ℝ) / q + 1) * (2 * Real.log q + 3)

open scoped Classical in
def polynomial_prime_factor_condition : Prop :=
  ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η → η ≤ 1 / 8 →
    (∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
    ∃ (z₀ : ℕ) (K : ℝ), ∀ z : ℕ, z₀ ≤ z → ∃ C : ℝ, ∀ X : ℕ,
      ∑ p ∈ Finset.range (X + 1) with
          ((p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)),
        Real.log p ≤ K * X * Real.log z / z + C * (X : ℝ) ^ (1 - η / 2)

def dirichlet_series_upper_bound : Prop :=
  ∀ (a : ℕ → ℝ) (α β θ : ℝ), (∀ n, 0 ≤ a n) → 0 ≤ α → 0 < θ → θ ≤ 1 →
    (∀ X : ℕ, ∑ n ∈ Finset.range (X + 1), a n ≤ α * X + β * (X : ℝ) ^ (1 - θ)) →
      ∃ C : ℝ, ∀ x : ℝ, 1 < x → x ≤ 2 →
        Summable (fun n : ℕ => a n / (n : ℝ) ^ x) ∧ ∑' n : ℕ, a n / (n : ℝ) ^ x ≤ 2 * α / (x - 1) + C

def prime_reduction_criterion : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → avoids_prime_squares_on_units f →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℕ, c₀ * (primorial_sq z).totient ≤ (bounded_adjoint_lattice_of_intertwining f z).card

def mangoldt_progression_series_lower_bound : Prop :=
  ∀ (q : ℕ) (S : Finset ℕ), 1 ≤ q → (∀ a ∈ S, a < q ∧ a.Coprime q) →
    ∃ C : ℝ, ∀ x : ℝ, 1 < x → x ≤ 2 →
      ((S.card : ℝ) / q.totient) / (x - 1) - C ≤
        ∑' n : ℕ, (if n % q ∈ S then ArithmeticFunction.vonMangoldt n else 0) / (n : ℝ) ^ x

def mangoldt_nonprime_series_bound : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 1 < x →
    Summable (fun n : ℕ => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ x) ∧
      ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) ^ x ≤ C

def infinite_primes_with_squarefree_values_1 : Prop :=
  ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → avoids_prime_squares_on_units f → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

end w_arith.FinitePolynomialEstimates
