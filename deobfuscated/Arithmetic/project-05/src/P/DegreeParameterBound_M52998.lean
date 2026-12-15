import P.DegreeGrowthBound_M34033
import P.AffineChartOfStalkCondition_M73618
import P.FiniteSetLogBound_M62387

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

def degree_parameter_bound (d q t : ℕ) : ℕ := (marked_ideal_order q t ^ 2 + 10) * (d + 1) + degree_growth_bound_5 q t + 1

def combined_parameter_bound (B : ℕ → ℕ → ℕ) (d q t : ℕ) : ℕ :=
  recursive_complexity_bound combined_polynomial_bound_1 (ValuationOperatorBounds.polynomial_size_bound_add_three q) (degree_growth_bound_5 q t) d q t (B (degree_parameter_bound d q t) (blockSize_1 (polynomial_complexity_bound_of_functions d q t)))
    ((B (degree_parameter_bound d q t) (blockSize_1 (polynomial_complexity_bound_of_functions d q t)) + 1) * blockSize_1 (polynomial_complexity_bound_of_functions d q t))

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
