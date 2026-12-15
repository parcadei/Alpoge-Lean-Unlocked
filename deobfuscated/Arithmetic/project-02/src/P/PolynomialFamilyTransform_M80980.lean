module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R]

def polynomial_family_transform (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def scalar_extension_combine (G u : R[X][Y]) : R[X][Y] :=
  derivative G * polynomial_family_transform u - polynomial_family_transform G * derivative u

def scalar_extension_ternary (G d a : R[X][Y]) : R[X][Y] :=
  d * scalar_extension_combine G a - a * scalar_extension_combine G d

abbrev degree_polynomial_data (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def coordinate_reindex_condition {d : ℕ} (A : degree_polynomial_data d → R) : R[X][Y] :=
  ∑ q : degree_polynomial_data d, monomial q.1.2.val (monomial q.1.1.val (A q))

def bivariate_coeff_1 (d : ℕ) (u : R[X][Y]) (q : degree_polynomial_data d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def polynomial_bound_reindex {n : ℕ} (A : degree_polynomial_data n → R) : R[X][Y] :=
  Y ^ n + coordinate_reindex_condition fun q => if q.1.2.val < n then A q else 0

def coefficient_family_condition {α : Type} [DecidableEq α] {d : ℕ} (L : α → degree_polynomial_data d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * bivariate_coeff_1 d (v b) q = if a = b then 1 else 0

def indexed_bivariate_polynomial (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end w_arith.scalar_extension_condition_1
