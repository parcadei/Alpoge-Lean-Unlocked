import Statements.AbcInequalityRelative
import P.FixedDegreeInequality_M25374

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace AbcInequalityRelativeProofB

theorem absolute_log_height_eq_2 : @AbcInequalityRelative.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht := rfl
theorem logarithmic_radical_eq_2 : @AbcInequalityRelative.AbcStatement.logarithmicRadical = @_root_.AbcStatement_1.logarithmicRadical_1 := rfl
theorem all_fields_at_eq_2 : @AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt = @_root_.w_arith.Flat.AllFieldsAt_1 := rfl
theorem slope_two_with_eq_2 : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith = @_root_.w_arith.Flat.SlopeTwoWith_1 := rfl
theorem abc_slope_one_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneWith = @_root_.w_arith.Flat.SlopeOneWith_1 := rfl
theorem mordell_field_term_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoExplicit = @_root_.w_arith.Flat.SlopeTwoExplicit_1 := rfl
theorem mordell_all_degrees_eq : @AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit = @_root_.w_arith.Flat.SlopeOneExplicit_1 := rfl

theorem sta_101 : AbcInequalityRelative.AllDegrees = (_root_.w_arith.Flat.SlopeTwoExplicit_1 ∧ _root_.w_arith.Flat.SlopeOneExplicit_1) := rfl

theorem statement_proved_2 : AbcInequalityRelative.AllDegrees := Eq.mpr sta_101 (⟨_root_.w_arith.Flat.explicit_slope_two, _root_.w_arith.Flat.slope_one_explicit⟩ : _root_.w_arith.Flat.SlopeTwoExplicit_1 ∧ _root_.w_arith.Flat.SlopeOneExplicit_1)

end AbcInequalityRelativeProofB
