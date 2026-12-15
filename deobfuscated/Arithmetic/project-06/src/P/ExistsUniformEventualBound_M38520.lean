import P.FixedDegreeInequality_M99069
import P.ExistsPolynomialSpecialization_M34273
import P.PolynomialParameterBoundOfPowLe_M87355

namespace PrimeValuations

theorem valuation_descent_of_reduction {a e b : ℕ} (h : GaloisImages_1.ExplicitBounds_1 (AbcStatement_1.tower_1 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : GaloisImages_1.Uniform_1 (2 ^ 2 ^ b) := mono (exists_polynomial_specialization _ _ h) (pol_103 h₁ h₂ h₃)

theorem exists_uniform_eventual_bound : GaloisImages_1.Uniform_1 (2 ^ 2 ^ 2 ^ 20) :=
  valuation_descent_of_reduction (log_height_le_count_add_log_discr_add_error (w_arith.AllDegreesForm_1.Bounded_1.CoreDefinitions.fixed_degree_inequality 10)) (by norm_num) (by norm_num) (by norm_num)

end PrimeValuations
