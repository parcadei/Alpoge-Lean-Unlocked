module
public import P.BoundedAdjointLatticeOfIntertwining_M47958

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial

def squarefree_value_condition : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a.Coprime q →
    Filter.Tendsto (fun X : ℕ => ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % q = a % q}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (1 / (q.totient : ℝ)))

def polynomial_value_size (f : ℤ[X]) (z : ℕ) : ℝ := ((bounded_adjoint_lattice_of_intertwining f z).card : ℝ) / (primorial_sq z).totient

def integer_polynomial_level_bound (f : ℤ[X]) (l : ℕ) : ℕ :=
  {a ∈ Finset.range (l ^ 2) | (a : ℕ).Coprime l ∧ ¬ (l : ℤ) ^ 2 ∣ f.eval ((a : ℕ) : ℤ)}.card

open scoped Classical in
def prime_value_count (f : ℤ[X]) (X : ℕ) : ℕ :=
  {p ∈ Finset.range (X + 1) | p.Prime ∧ Squarefree (f.eval ((p : ℕ) : ℤ))}.card

def prime_square_totient_product_formula : Prop :=
  ∀ (f : ℤ[X]) (z : ℕ),
    polynomial_value_size f z = ∏ l ∈ Finset.range (z + 1) with l.Prime, (integer_polynomial_level_bound f l : ℝ) / (l ^ 2).totient

def prime_input_condition : Prop :=
  squarefree_value_condition → ∀ (f : ℤ[X]) (z : ℕ),
    Filter.Tendsto (fun X : ℕ =>
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorial_sq z ∈ bounded_adjoint_lattice_of_intertwining f z}.card : ℝ) * Real.log X / X)
      Filter.atTop (nhds (polynomial_value_size f z))

def prime_value_density_limit : Prop :=
  squarefree_value_condition → ∀ (f : ℤ[X]) (η : ℝ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → 0 < η →
    η ≤ 1 / 8 → (∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) →
      ∃ c : ℝ, Filter.Tendsto (polynomial_value_size f) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun X : ℕ => (prime_value_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c)

end w_arith.FinitePolynomialEstimates
