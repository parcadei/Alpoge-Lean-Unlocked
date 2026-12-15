import Statements.FourTermEquation
import P.ExistsBoundedIntegralVectors_M20912

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace FourTermEquationProofA

theorem absolute_log_height_eq_2 : @FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm.count = @_root_.w_arith.LevelSeven_1.Field.count_1 := rfl
theorem logarithmic_radical_eq_2 : @FourTermEquation.Arithmetic.PlaneOctic.HeightLe = @_root_.w_arith.PlaneOctic_1.HeightLe_1 := rfl
theorem all_fields_at_eq_2 : @FourTermEquation.Arithmetic.PlaneOctic.OffLines = @_root_.w_arith.PlaneOctic_1.OffLines_1 := rfl

theorem sta_101 : FourTermEquation.Bound = (_root_.w_arith.PlaneOctic_1.OffLines_1) := rfl

theorem statement_proved_2 : FourTermEquation.Bound := Eq.mpr sta_101 _root_.w_arith.PlaneOctic_1.off_lines

end FourTermEquationProofA
