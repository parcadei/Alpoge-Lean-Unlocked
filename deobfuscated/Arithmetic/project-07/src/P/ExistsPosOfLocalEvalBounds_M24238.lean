module
public import Mathlib

@[expose] public section

open Polynomial

namespace w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1

def integer_polynomial_size (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def integer_polynomial_size_3 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def recursive_quadratic_bound : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (recursive_quadratic_bound S ((N + 1) * N))

def growth_index_bound (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def factorial_mul_height_pow_sum (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def exists_pos_of_local_eval_bounds (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end w_arith.exists_symplectic_action_with_shift.ExplicitInequalities_1
