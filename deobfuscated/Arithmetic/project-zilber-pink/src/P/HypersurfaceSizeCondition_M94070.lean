import P.ExistsBoundedAnnihilatorOfAeval_M35780
import P.ExistsLocalAnalyticTest_M73067

set_option autoImplicit false
namespace PolynomialMethods.multivariate_polynomial_condition_29
open finite_scale_index
def hypersurface_size_condition_1 (F : ℕ → ℕ) := valuation_derivation_principle F fun D R b => ∀ x ∈ D.X, ∀ a : complex_coordinate_condition D.n ℤ, fib_100.centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) → (∀ i, |a i| ≤ R) → ∃ G q m, indexed_polynomial_row.BoundedPolynomialMatrixData D a b G q m
end PolynomialMethods.multivariate_polynomial_condition_29
