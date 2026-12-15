import Statements.SzpiroConjectureSharp
import P.OverField_M62298

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SzpiroConjectureSharpProofF.definitions_eq_2 :
    @SzpiroConjectureSharp.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @SzpiroConjectureSharp.Corollaries.DivAt = @_root_.Corollaries_1.DivAt_1 ∧
    @SzpiroConjectureSharp.Corollaries.IntegralAt = @_root_.Corollaries_1.IntegralAt_1 ∧
    @SzpiroConjectureSharp.Corollaries.IsModelAt = @_root_.Corollaries_1.IsModelAt_1 ∧
    @SzpiroConjectureSharp.Corollaries.minDiscOrd = @_root_.Corollaries_1.minDiscOrd_1 ∧
    @SzpiroConjectureSharp.Corollaries.condExp = @_root_.Corollaries_1.condExp_1 ∧
    @SzpiroConjectureSharp.Corollaries.logMinDisc = @_root_.Corollaries_1.logMinDisc_1 ∧
    @SzpiroConjectureSharp.Corollaries.logTameCond = @_root_.Corollaries_1.logTameCond_1 ∧
    @SzpiroConjectureSharp.Corollaries.jInv = @_root_.Corollaries_1.jInv_1 ∧
    @SzpiroConjectureSharp.Corollaries.naiveCurveHeight = @_root_.Corollaries_1.naiveCurveHeight_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureSharpProofF.szpiro_field_sharp_eq : @SzpiroConjectureSharp.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries_1.SzpiroFieldSharpWith_1 := rfl

theorem SzpiroConjectureSharpProofF.j_invariant_height_field_sharp_eq : @SzpiroConjectureSharp.Corollaries.JInvariantHeightFieldSharpWith = @_root_.Corollaries_1.JInvariantHeightFieldSharpWith_1 := rfl

theorem SzpiroConjectureSharpProofF.generalised_szpiro_field_sharp_eq : @SzpiroConjectureSharp.Corollaries.GeneralisedSzpiroFieldSharpWith = @_root_.Corollaries_1.GeneralisedSzpiroFieldSharpWith_1 := rfl

theorem SzpiroConjectureSharpProofF.sta_101 : SzpiroConjectureSharp.OverField = (type_of% @w_arith.SzpiroConjectureSharp_2.OverField_1) := by
  unfold SzpiroConjectureSharp.OverField
  first
    | (rw [SzpiroConjectureSharpProofF.szpiro_field_sharp_eq, SzpiroConjectureSharpProofF.j_invariant_height_field_sharp_eq, SzpiroConjectureSharpProofF.generalised_szpiro_field_sharp_eq]; done)
    | (rw [SzpiroConjectureSharpProofF.szpiro_field_sharp_eq, SzpiroConjectureSharpProofF.j_invariant_height_field_sharp_eq, SzpiroConjectureSharpProofF.generalised_szpiro_field_sharp_eq]; rfl)

theorem SzpiroConjectureSharpProofF.statement_proved_2 : SzpiroConjectureSharp.OverField :=
  SzpiroConjectureSharpProofF.sta_101.mpr @w_arith.SzpiroConjectureSharp_2.OverField_1
