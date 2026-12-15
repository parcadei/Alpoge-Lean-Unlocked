import P.SharpInequalityAllDegrees_M66801
import P.RelativeAt_M29007

namespace w_arith.RelativeForm_1
open NumberField

theorem sharp_inequality_all_degrees_of_relative_abc (h : relative_abc_condition) : AbcStatement_1.SharpInequalityAllDegrees_1 :=
  fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat, AbcStatement_1.tower_1] using this

end w_arith.RelativeForm_1
