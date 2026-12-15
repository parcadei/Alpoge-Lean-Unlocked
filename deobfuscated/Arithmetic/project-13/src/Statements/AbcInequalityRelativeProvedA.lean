import Statements.AbcInequalityRelative
import P.ModelLiftingPrinciples_M23062

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofA

theorem absolute_log_height_eq_2 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht := rfl
theorem logarithmic_radical_eq_2 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement_1.logarithmicRadical_1 := rfl
theorem all_fields_at_eq_2 : @AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt = @_root_.w_arith.RelativeForm_1.RelativeAt_1 := rfl
theorem slope_two_with_eq_2 : @AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree = @_root_.w_arith.FixedDegree_1.AbcRelativeFixedDegree_1 := rfl

theorem sta_101 : AbcInequalityRelative.RelativeForm = (_root_.w_arith.FixedDegree_1.AbcRelativeFixedDegree_1) := rfl

theorem statement_proved_2 : AbcInequalityRelative.RelativeForm := Eq.mpr sta_101 _root_.w_arith.FixedDegree_1.relative_abc_fixed_degree

end AbcInequalityRelativeProofA
