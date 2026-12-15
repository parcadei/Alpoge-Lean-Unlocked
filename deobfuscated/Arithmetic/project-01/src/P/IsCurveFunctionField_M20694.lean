import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

variable {L : Type} [Field L]

noncomputable def degree_of_var_sub_const_le_one (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def bivariate_degree_1 (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | degree_of_var_sub_const_le_one G ≤ p ∧ bivariate_degree_1 G ≤ q}

def affine_ratio_polynomial_locus (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def IsCurveFunctionField (m : ℕ) (characteristic_locus : L[X][X]) : Prop :=
  Irreducible characteristic_locus ∧ 1 ≤ degree_of_var_sub_const_le_one characteristic_locus ∧ degree_of_var_sub_const_le_one characteristic_locus ≤ m ∧ 1 ≤ bivariate_degree_1 characteristic_locus ∧ bivariate_degree_1 characteristic_locus ≤ m

end NumberFieldPolynomials_1
