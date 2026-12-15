import P.LogResidueNormAndArithmeticBounds_M47644
import P.PowFourHalfSizeSubOne_M84298

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

def computable_bound_transform (B : ℕ → ℕ) : ℕ → ℕ := degree_bound_of_function (E.constantH_1 (E.constantC_1 B))

def computable_iteration_bound_1 (B : ℕ → ℕ) (q n : ℕ) : ℕ := matrix_degree_bound_1 B (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_complexity_bound_9 q) q n

def recursive_degree_estimate (B : ℕ → ℕ) (n : ℕ) : ℕ := computable_iteration_bound_1 (computable_bound_transform B) 3 (n + 1)

def computability_condition_18 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → Computable fun n => 9 * recursive_degree_estimate B n * (recursive_degree_estimate B n).factorial

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
