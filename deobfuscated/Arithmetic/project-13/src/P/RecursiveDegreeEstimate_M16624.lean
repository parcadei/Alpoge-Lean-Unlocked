import P.LogResidueNormAndArithmeticBounds_M47644
import P.PowFourHalfSizeSubOne_M84298

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

def computable_iteration_bound_1 (B : ℕ → ℕ) (q n : ℕ) : ℕ :=
  matrix_degree_bound_1 B (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_index q) q n

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
