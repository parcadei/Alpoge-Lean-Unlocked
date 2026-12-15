import Statements.PolynomialValues
import P.NotOntoNat_M03983

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofA

theorem absolute_log_height_eq_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation = @_root_.w_arith.Deduction_1.BinaryValues_1.ev := rfl
theorem logarithmic_radical_eq_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation = @_root_.w_arith.Deduction_1.BinaryValues_1.val := rfl
theorem all_fields_at_eq_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew = @_root_.w_arith.Deduction_1.BinaryValues_1.LandauFew_1 := rfl
theorem slope_two_with_eq_2 : @PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow = @_root_.w_arith.Deduction_1.BinaryValues_1.FewIfBelow_1 := rfl

theorem sta_101 : PolynomialValues.FewValues = (_root_.w_arith.Deduction_1.BinaryValues_1.FewIfBelow_1) := rfl

theorem statement_proved_2 : PolynomialValues.FewValues := Eq.mpr sta_101 _root_.w_arith.Deduction_1.BinaryValues_1.few_if_below

end PolynomialValuesProofA
