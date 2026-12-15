import Statements.SzpiroConjecture
import P.OverRationals_M04824

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroConjectureProofB.abc_tower_eq : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 := rfl

theorem SzpiroConjectureProofB.definitions_eq_2 :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries_1.ConductorCount_1.HasCoefficientOrders_1 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries_1.ConductorCount_1.HasCuspAtOrigin_1 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries_1.ConductorCount_1.cubicDisc_1 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries_1.ConductorCount_1.HasStarOrders_1 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries_1.ConductorCount_1.SatisfiesStarCondition_1 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries_1.ConductorCount_1.IsModelOf_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureProofB.globally_minimal_eq : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.Corollaries_1.IsGloballyMinimal_1 := rfl

theorem SzpiroConjectureProofB.size_root_eq : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.Corollaries_1.sizeRoot_1 := rfl

theorem SzpiroConjectureProofB.integer_constant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.w_arith.ExplicitConstantsForm_1.integerConstant_1 := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.w_arith.ExplicitConstantsForm_1.integerConstant_1
  rw [SzpiroConjectureProofB.abc_tower_eq]

theorem SzpiroConjectureProofB.ogg_values_eq : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.Corollaries_1.ConductorCount_1.oggValues_1 := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_4673 n, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_11857, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_12436, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_4618, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_5960 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_5960 (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_2413, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_3775, h1, h2, h3⟩
    · exact ⟨W, _root_.Corollaries_1.ConductorCount_1.SzpiroCase.h_arg_14552, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SzpiroConjectureProofB.period_quadratic_expansion : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries_1.ConductorCount_1.conductorExponent_1 := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.Corollaries_1.ConductorCount_1.conductorExponent_1
  rw [SzpiroConjectureProofB.ogg_values_eq]

theorem SzpiroConjectureProofB.conductor_eq : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.Corollaries_1.ConductorCount_1.conductor_1 := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.Corollaries_1.ConductorCount_1.conductor_1
  first
    | (rw [SzpiroConjectureProofB.period_quadratic_expansion]; done)
    | (rw [SzpiroConjectureProofB.period_quadratic_expansion]; rfl)

theorem SzpiroConjectureProofB.sta_101 : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1.OverRationals_1 n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [SzpiroConjectureProofB.conductor_eq, SzpiroConjectureProofB.integer_constant_eq, SzpiroConjectureProofB.size_root_eq, SzpiroConjectureProofB.globally_minimal_eq]; done)
    | (rw [SzpiroConjectureProofB.conductor_eq, SzpiroConjectureProofB.integer_constant_eq, SzpiroConjectureProofB.size_root_eq, SzpiroConjectureProofB.globally_minimal_eq]; rfl)

theorem SzpiroConjectureProofB.statement_proved_2 : SzpiroConjecture.OverRationals :=
  SzpiroConjectureProofB.sta_101.mpr fun n W hΔ hW B hB => (@w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1.OverRationals_1 n W hΔ hW B hB).1
