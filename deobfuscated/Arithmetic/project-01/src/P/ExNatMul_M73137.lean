import P.FieldRangeLeOfRatiosGenerate_M71913

namespace ComplexArithmetic.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem ex_nat_mul (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end ComplexArithmetic.K
