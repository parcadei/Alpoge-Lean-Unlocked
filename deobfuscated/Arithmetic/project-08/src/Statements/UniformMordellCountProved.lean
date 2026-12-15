import Statements.UniformMordellCountDefinitions
import P.DegreeBoundSpec_M25770

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace UniformMordellCountProof

theorem bound : @UniformMordellCount.Arithmetic.CurveBounds.degreeBound = @_root_.w_arith.CurveBounds_1.degreeBound_1 := rfl

theorem sta_101 : UniformMordellCount.Statement ↔ (type_of% @_root_.w_arith.SmoothCurve_1.degree_bound_spec) := by
  unfold UniformMordellCount.Statement
  rw [bound]
  exact UniformMordellCount_1.points _

theorem statement_proved_2 : UniformMordellCount.Statement := sta_101.mpr _root_.w_arith.SmoothCurve_1.degree_bound_spec

end UniformMordellCountProof

end
