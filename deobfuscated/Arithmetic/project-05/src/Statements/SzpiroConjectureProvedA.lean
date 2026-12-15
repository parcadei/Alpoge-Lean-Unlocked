import Statements.SzpiroConjecture
import P.SzpiroConstantConditionInitialGrowthBo_M52474
import P.ComputableRationalFieldBound_M25538

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroConjectureProofA.abc_tower_eq : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 := rfl

theorem SzpiroConjectureProofA.definitions_eq_2 :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.Corollaries_1.DivAt_1 ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.Corollaries_1.IntegralAt_1 ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.Corollaries_1.IsModelAt_1 ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.Corollaries_1.minDiscOrd_1 ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.Corollaries_1.condExp_1 ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.Corollaries_1.logMinDisc_1 ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.Corollaries_1.logTameCond_1 ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.Corollaries_1.szpiroIndex_1 ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries_1.szpiroFieldSharpConst_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureProofA.sharp_constant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.w_arith.ExplicitConstantsForm_1.sharpConstant_1 := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.w_arith.ExplicitConstantsForm_1.sharpConstant_1
  rw [SzpiroConjectureProofA.abc_tower_eq]

theorem SzpiroConjectureProofA.sum_assignment_terms : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries_1.SzpiroFieldSharpWith_1 := rfl

theorem SzpiroConjectureProofA.eq_of_valuation_sub_lt_one : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries_1.szpiroFieldSharpConst_1 := rfl

theorem SzpiroConjectureProofA.sta_101 :
    SzpiroConjecture.OverField = (type_of% (@w_arith.NatBounds.NaturalBounds_1.sharp_szpiro_and_j_invariant_height_field_bounds).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @w_arith.NatBounds.SzpiroConjecture_1.ConstantComputable_1) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [SzpiroConjectureProofA.sharp_constant_eq, SzpiroConjectureProofA.sum_assignment_terms, SzpiroConjectureProofA.eq_of_valuation_sub_lt_one]
  exact ⟨rfl, rfl⟩

theorem SzpiroConjectureProofA.statement_proved_2 : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨SzpiroConjectureProofA.sta_101.1.mpr (@w_arith.NatBounds.NaturalBounds_1.sharp_szpiro_and_j_invariant_height_field_bounds).1,
    SzpiroConjectureProofA.sta_101.2.mpr @w_arith.NatBounds.SzpiroConjecture_1.ConstantComputable_1⟩
