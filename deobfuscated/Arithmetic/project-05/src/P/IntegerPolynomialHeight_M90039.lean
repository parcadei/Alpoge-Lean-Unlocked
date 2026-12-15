module
public import P.PolynomialComplexity_M34241

@[expose] public section

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial

def integer_polynomial_height_1 (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def polynomial_height_complexity_bound (r H k : ℕ) : ℕ := (integer_polynomial_height_1 r H * H) ^ k

def two_parameter_polynomial_degree_bound (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def polynomial_degree_cutoff (r H N : ℕ) : ℕ := two_parameter_polynomial_degree_bound 2 (4 * r * N) * ((r + 1) * (H + 1))

def polynomial_cutoff_complexity_budget (r H k N Cb : ℕ) : ℕ :=
  r + polynomial_degree_cutoff r H N * (Cb + 5 * (polynomial_height_complexity_bound r H 2 * two_parameter_polynomial_degree_bound r 100)) +
    5 * (polynomial_height_complexity_bound r H k * two_parameter_polynomial_degree_bound r 100)

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
