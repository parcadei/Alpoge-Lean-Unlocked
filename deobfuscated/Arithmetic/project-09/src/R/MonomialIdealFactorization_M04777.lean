import Mathlib

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeGeometry_7

variable {X : Scheme.{u}}

def boundary_ideal_condition_1 (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι = ∏ i : Fin E.length, (E.get i).comap U.ι ^ a i

structure MonomialIdealFactorization (E : List X.IdealSheafData) (I M N : X.IdealSheafData) :
    Prop where
  eq_mul : I = M * N
  support_subset_union : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)
  monomial : boundary_ideal_condition_1 E M
  polynomial_reduction_4 : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
    (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
    ¬ C ⊆ (N.support : Set X)

end SchemeGeometry_7
