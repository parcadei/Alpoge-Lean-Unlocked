import P.DegreeCoefficientBounds_M02142
import P.Tower_M26075

namespace w_arith.FieldPointFunctor
open AbcStatement_1 (tower_1)
open AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1

def abstract_bound_condition : Prop := (bombieri_lang_height_bound_4 fun g => tower_1 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (bombieri_lang_height_bounds_1 fun g => tower_1 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ exponent_growth_condition_1 fun g => tower_1 3 (10 ^ 26 * (g + 1) ^ 30)

end w_arith.FieldPointFunctor
