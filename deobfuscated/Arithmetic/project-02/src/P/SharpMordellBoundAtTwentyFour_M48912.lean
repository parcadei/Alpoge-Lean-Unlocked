import P.SharpMordellBoundHolds_M33438
import P.SharpMordellConjectureHolds_M14962
import P.LeJumpOfTwoIterateBounds_M41330

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

theorem sharp_mordell_bound_at_twenty_four : sharp_mordell_bound_condition (mordell_bound_1 24) :=
  field_estimate_of_line_and_cover_bounds sharp_mordell_bound_holds weighted_level_hypotheses.field_compatibility (mordell_bound_le_succ 23) (fun s => (eventually_uniform_galois_estimate s).1)
    fun s g n pos le => (((eventually_uniform_galois_estimate s).2 g pos).2 n le).1

theorem mordell_field_bound : iterate_bound_condition (mordell_bound_1 24) := field_bound_of_sharp_mordell sharp_mordell_conjecture_holds_2 sharp_mordell_bound_at_twenty_four

end w_arith.SmoothCurve_1
