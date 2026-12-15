module
public import P.HomogeneousBinaryMap_M53531

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

namespace HomogeneousBinaryMap

variable {F : Type} [Field F] {δ : ℕ} (f : HomogeneousBinaryMap F δ)

def exists_nonzero_coeff_expansion (e : Fin 2) (a : ℕ) : F := (f.form e).coeff (Finsupp.single 0 a + Finsupp.single 1 (δ - a))

def binary_coefficient_pair (p : Fin 2 × Fin (δ + 1)) : F := f.exists_nonzero_coeff_expansion p.1 p.2

def paired_coordinate_matrix : Matrix (Fin 2 × Fin δ) (Fin 2 × Fin δ) F := fun r c =>
  if (r.2 : ℕ) ≤ (c.2 : ℕ) + δ * (c.1 : ℕ) ∧ (c.2 : ℕ) + δ * (c.1 : ℕ) ≤ δ + r.2 then
    f.exists_nonzero_coeff_expansion r.1 (δ + r.2 - ((c.2 : ℕ) + δ * (c.1 : ℕ)))
  else 0

def bivariate_resultant : F := f.paired_coordinate_matrix.det

def iterate_forms : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterate_forms i) (f.form e)

def indexed_binary_polynomial_1 (j : ℕ) (a : Fin j → Fin δ) : MvPolynomial (Fin 2) F :=
  ∏ i : Fin j, f.iterate_forms i 0 ^ (a i : ℕ) * f.iterate_forms i 1 ^ (δ - 1 - a i)

def iterated_derivative_bound (v : AbsoluteValue F ℝ) : Prop :=
  IsNonarchimedean v ∧ v f.bivariate_resultant = (⨆ p, v (f.binary_coefficient_pair p)) ^ (2 * δ)

end HomogeneousBinaryMap

def polynomial_absolute_value {F : Type} [Field F] {σ : Type} (P : MvPolynomial σ F) (v : AbsoluteValue F ℝ) : ℝ :=
  ⨆ s : P.support, v (P.coeff s)

end w_arith.uniform_boundedness_of_preperiodic_points
