module
public import P.BivariateLift_M08967
public import P.BoundedAdjointLatticeOfIntertwining_M47958
public import P.PolynomialConditionOfAuxiliaryBounds_M03900

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def exists_nonneg_polynomial_approximation_constant : Prop := ∀ n t : ℕ, 2 ≤ n → ∃ A : ℝ, 0 ≤ A ∧ polynomial_approximation_bound_1 n (1 / ((t : ℝ) + 1)) A

def prime_ideal_estimate_1 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k → integer_polynomial_weight f k = Corollaries_1.four_term_relation.logarithmic_coefficient_size f k

def polynomial_prime_growth_condition : Prop := ∀ n : ℤ, Squarefree n ↔ prime_power_condition_2 2 n

def constant_power_free_count : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 → ∀ k : ℕ, 2 ≤ k → ∀ X : ℕ,
    (polynomial_solution_count f k X : ℝ) = integer_polynomial_weight f k * X

def infinite_squarefree_prime_values_of_constant : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = 0 →
    (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
      {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def polynomial_prime_size_condition : Prop :=
  ∀ f : ℤ[X], (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) → avoids_prime_squares_on_units f

def prime_polynomial_hypothesis_3 : Prop :=
  exists_nonneg_polynomial_approximation_constant → ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * Corollaries_1.differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤
          H ^ A * (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness f a b).natAbs : ℝ)

def polynomial_prime_reduction : Prop := exists_nonneg_polynomial_approximation_constant → Corollaries_1.differential_exactness_dedekind_property

end w_arith.FinitePolynomialEstimates
