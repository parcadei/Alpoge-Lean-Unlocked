import Statements.EffectiveMordellSharp
import P.ExistsPolynomialRelationOnCone_M83497

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofB

theorem absolute_log_height_eq_2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht := rfl
theorem logarithmic_radical_eq_2 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Place = @_root_.w_arith.PlaneModel_1.Place_1 := rfl
theorem all_fields_at_eq_2 : @EffectiveMordellSharp.Arithmetic.PlaneModel.Genus = @_root_.w_arith.PlaneModel_1.Genus_1 := rfl
theorem slope_two_with_eq_2 : @EffectiveMordellSharp.Arithmetic.PlaneModel.HasLargeHeight = @_root_.w_arith.PlaneModel_1.HasLargeHeight_1 := rfl
theorem abc_slope_one_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.Type' = @_root_.w_arith.IntegralPoints_1.Type_sym := rfl
theorem mordell_field_term_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.fieldTerm = @_root_.w_arith.IntegralPoints_1.AllDegrees_1.fieldTerm_1 := rfl
theorem mordell_all_degrees_eq : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell = @_root_.w_arith.IntegralPoints_1.AllDegrees_1.Mordell_1 := rfl
theorem siegel_eq_arithmetic_siegel : @EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Siegel = @_root_.w_arith.IntegralPoints_1.AllDegrees_1.Siegel_1 := rfl

theorem sta_101 : EffectiveMordellSharp.AllDegrees = (_root_.w_arith.IntegralPoints_1.AllDegrees_1.Mordell_1 ∧ _root_.w_arith.IntegralPoints_1.AllDegrees_1.Siegel_1) := rfl

theorem statement_proved_2 : EffectiveMordellSharp.AllDegrees := Eq.mpr sta_101 (⟨_root_.w_arith.IntegralPoints_1.AllDegrees_1.mordell_theorem, _root_.w_arith.IntegralPoints_1.AllDegrees_1.exi_130⟩ : _root_.w_arith.IntegralPoints_1.AllDegrees_1.Mordell_1 ∧ _root_.w_arith.IntegralPoints_1.AllDegrees_1.Siegel_1)

end EffectiveMordellSharpProofB
