import Mathlib

noncomputable section
namespace w_arith.IntegralPoints_1
open MvPolynomial

def inp_100 (δ H : ℕ) : ℕ := (15 * (δ + 1)) ^ (5 * 10 ^ 16) * (H + 1)

def Sized_1 (f : MvPolynomial (Fin 2) ℤ) (δ H : ℕ) : Prop := f.totalDegree ≤ δ ∧ ∀ m, |f.coeff m| ≤ 2 ^ H

def multivariate_degree_condition_7 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized_1 f δ H →
  ({z : Fin 2 → ℤ | eval z f = 0}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ inp_100 δ H) ∧
  ({z : Fin 2 → ℤ | eval z f = 0 ∧ 0 ≤ z}.Finite → ∀ z : Fin 2 → ℤ, eval z f = 0 → 0 ≤ z → ∀ j, |z j| ≤ 2 ^ inp_100 δ H)

def polynomial_degree_growth_condition_1 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized_1 f δ H → ∀ z : Fin 2 → ℤ, eval z f = 0 →
  ∃ w : Fin 2 → ℤ, eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ inp_100 δ H

def eval_bivariate_terms (L : List (ℕ × ℕ × ℤ)) (x y : ℤ) : ℤ := (L.map fun c => c.2.2 * x ^ c.1 * y ^ c.2.1).sum

def multivariate_height_condition_4 : Prop :=
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℤ, eval_bivariate_terms L x y = 0) ∧
  (ComputablePred fun L : List (ℕ × ℕ × ℤ) => ∃ x y : ℕ, eval_bivariate_terms L x y = 0)

end w_arith.IntegralPoints_1
