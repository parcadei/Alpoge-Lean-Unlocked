import P.ArithmeticBoundOfHeight_M48495
import P.PrimrecPow_M09318

namespace w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
open Polynomial w_arith.FiniteIndexFilters.ExplicitInequalities_1

theorem integer_ring_bound : uniform_polynomial_bound_condition_2 (recursive_parameter_bound_2 computation_bound) :=
  arithmetic_bound_of_height computable_bound_spec

theorem integer_polynomial_effective_bound : integer_polynomial_bound_condition (polynomial_iteration_bound computation_bound) :=
  integer_estimate_of_core_bound computable_bound_spec

theorem integer_polynomial_comparison : computable_polynomial_bounds (derived_polynomial_bound computation_bound) (integral_polynomial_bound computation_bound) :=
  paired_integer_estimate_of_core_bound computable_bound_spec

theorem infinite_primes_with_squarefree_values {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : avoids_prime_squares_on_units f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  infinite_primes_squarefree_eval computable_bound_spec hsep hr hl

theorem computable_parameter_and_polynomial_bounds :
    Computable (fun x : ℕ × ℕ × ℕ => recursive_parameter_bound_2 computation_bound x.1 x.2.1 x.2.2) ∧
      Computable₂ (polynomial_iteration_bound computation_bound) ∧
      Computable (fun x : ℕ × ℕ × ℕ => derived_polynomial_bound computation_bound x.1 x.2.1 x.2.2) ∧
      Computable (integral_polynomial_bound computation_bound) :=
  computable_squarefree_bounds_of_computable computable_binary_bound

end w_arith.FinitePolynomialEstimates.ExplicitInequalities_1
