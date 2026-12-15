import Statements.EffectiveMordellSharp
import P.EnergyGapLePerturbedNormSq_M87023

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveMordellSharpProofA

theorem absolute_log_height_eq_2 : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht := rfl
theorem logarithmic_radical_eq_2 : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.w_arith.D.Smooth_1 := rfl
theorem all_fields_at_eq_2 : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.w_arith.D.SuperellipticCondition_1 := rfl
theorem slope_two_with_eq_2 : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.w_arith.D.hP_1 := rfl
theorem abc_slope_one_eq : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.w_arith.D.hU_1 := rfl
theorem mordell_field_term_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.w_arith.ArithmeticCoordinates.Superelliptic_1 := rfl
theorem mordell_all_degrees_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.w_arith.ArithmeticCoordinates.SmoothPlane_1 := rfl

theorem sta_101 : EffectiveMordellSharp.Special = (_root_.w_arith.ArithmeticCoordinates.SmoothPlane_1 ∧ _root_.w_arith.ArithmeticCoordinates.Superelliptic_1) := rfl

theorem statement_proved_2 : EffectiveMordellSharp.Special := Eq.mpr sta_101 (⟨_root_.w_arith.ArithmeticCoordinates.smooth_plane_bound, _root_.w_arith.ArithmeticCoordinates.superelliptic_bound⟩ : _root_.w_arith.ArithmeticCoordinates.SmoothPlane_1 ∧ _root_.w_arith.ArithmeticCoordinates.Superelliptic_1)

end EffectiveMordellSharpProofA
