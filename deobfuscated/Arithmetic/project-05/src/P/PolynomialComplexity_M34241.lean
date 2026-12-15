module
public import P.ExistsAlgClosedValuationExtension_M66040
public import P.DifferentialExactness_M42899

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def prime_power_condition_2 (k : ℕ) (n : ℤ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ n

open scoped Classical in
def polynomial_solution_count (f : ℤ[X]) (k X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | prime_power_condition_2 k (f.eval ((m : ℕ) : ℤ))}.card

def polynomial_complexity (f : ℤ[X]) (n : ℕ) : ℕ := {x ∈ Finset.range n | (n : ℤ) ∣ f.eval ((x : ℕ) : ℤ)}.card

def polynomial_count_bound_2 (f : ℤ[X]) (n X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card

def integer_polynomial_weight (f : ℤ[X]) (k : ℕ) : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) * polynomial_complexity f (d ^ k) / (d : ℝ) ^ k

def indexed_integer_polynomial_condition (f : ℤ[X]) (m : ℕ) : Prop :=
  f.eval ((m : ℕ) : ℤ) ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ m < p ^ 2 ∧ (p : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ)

open scoped Classical in
def projective_height (f : ℤ[X]) (X : ℕ) : ℕ := {m ∈ Finset.Icc 1 X | indexed_integer_polynomial_condition f m}.card

def relation_endomorphism (f : ℤ[X]) (S : Finset ℤ) : ℤ[X] := ∏ s ∈ S, f.comp (X + C s)

def polynomial_approximation_bound_1 (n : ℕ) (δ A : ℝ) : Prop :=
  ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
    (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * Corollaries_1.differential_exactness g a b ≠ 0 →
      A * (1 + B) ≤ Real.log (max |(a : ℝ)| |(b : ℝ)|) →
        ((n : ℝ) - 1 - δ) * Real.log (max |(a : ℝ)| |(b : ℝ)|) ≤
          Real.log (AbcStatement_1.naturalRadical_1 (b * Corollaries_1.differential_exactness g a b).natAbs)

end w_arith.FinitePolynomialEstimates
