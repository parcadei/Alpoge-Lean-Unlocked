module
public import P.PolynomialSizeBounds_M88090
public import P.Tower_M26075

@[expose] public section

namespace w_arith.V.number_field_polynomial_2
open w_arith.MonotoneChainCompleteness

def vojta_parameter_bound (b : ℕ) : ℕ := AbcStatement_1.tower_1 5 (10 ^ 16 * (b + 1) ^ 5)

def vojta_bound_and_conjecture : Prop := vojta_bound_condition_2 vojta_parameter_bound ∧ vojta_conjecture vojta_parameter_bound

end w_arith.V.number_field_polynomial_2
