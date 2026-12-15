import P.ExistsSectionDerivativeMatrix_M43400
set_option autoImplicit false

namespace RecursiveComplexity
open E291425

def Pol_100 (σ : ℕ) (a : base_field) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data_1 (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : ProjectiveEndomorphismData N d
  x : Fin (N + 1) → base_field
  W : Set (MvPolynomial (Fin (N + 1)) base_field)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, Pol_100 σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, Pol_100 σ (x j)
  filtered_piece_le_homogeneous_image : polynomial_family_admissible W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, Pol_100 σ (A.coeff m)

def polynomial_bound_growth_condition (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : Data_1 σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.polynomial_degree_set D.x D.W ↔ n + (G σ).factorial ∈ D.f.polynomial_degree_set D.x D.W)

def residue_model_polynomial_vector_condition : Prop := ∃ G : ℕ → ℕ, Computable G ∧ polynomial_bound_growth_condition G

end RecursiveComplexity
