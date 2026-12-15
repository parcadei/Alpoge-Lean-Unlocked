import Statements.PolynomialValues
import P.DegreeTwo_M06320

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialValuesProofB

theorem absolute_log_height_eq_2 : @PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking = @_root_.w_arith.Deduction_1.SectorPacking_1.SectorPacking_1 := rfl
theorem logarithmic_radical_eq_2 : @PolynomialValues.Arithmetic.Deduction.AnySector.sector = @_root_.w_arith.Deduction_1.AnySector_1.sector_1 := rfl
theorem all_fields_at_eq_2 : @PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo = @_root_.w_arith.Deduction_1.AnySector_1.DegreeTwo_1 := rfl

theorem sta_101 : PolynomialValues.Sectors = (_root_.w_arith.Deduction_1.AnySector_1.DegreeTwo_1 ∧ _root_.w_arith.Deduction_1.SectorPacking_1.SectorPacking_1) := rfl

theorem statement_proved_2 : PolynomialValues.Sectors := Eq.mpr sta_101 (⟨_root_.w_arith.Deduction_1.AnySector_1.degree_two, _root_.w_arith.Deduction_1.SectorPacking_1.sector_packing⟩ : _root_.w_arith.Deduction_1.AnySector_1.DegreeTwo_1 ∧ _root_.w_arith.Deduction_1.SectorPacking_1.SectorPacking_1)

end PolynomialValuesProofB
