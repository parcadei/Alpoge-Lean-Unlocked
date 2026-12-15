import Statements.SzpiroConjectureSharp
import P.OverRationals_M04824

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem SzpiroConjectureSharpProofQ.abc_tower_eq : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 := rfl

theorem SzpiroConjectureSharpProofQ.definitions_eq_2 :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.Corollaries_1.ConductorCount_1.HasCoefficientOrders_1 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.Corollaries_1.ConductorCount_1.HasCuspAtOrigin_1 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.Corollaries_1.ConductorCount_1.cubicDisc_1 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.Corollaries_1.ConductorCount_1.HasStarOrders_1 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.Corollaries_1.ConductorCount_1.SatisfiesStarCondition_1 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.Corollaries_1.ConductorCount_1.IsModelOf_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SzpiroConjectureSharpProofQ.two_cubic_shifted_form : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.Corollaries_1.twoCubic_1 := rfl

theorem SzpiroConjectureSharpProofQ.curve_area_eq_corollaries_curve_area : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.Corollaries_1.curveArea_1 := rfl

theorem SzpiroConjectureSharpProofQ.faltings_height_int_eq : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.Corollaries_1.faltingsHeightInt_1 := rfl

theorem SzpiroConjectureSharpProofQ.nonsingular_points_eq_corollaries_points : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.Corollaries_1.nonsingularPoints_1 := rfl

theorem SzpiroConjectureSharpProofQ.local_index_eq_root : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.Corollaries_1.localIndex_1 := rfl

theorem SzpiroConjectureSharpProofQ.tamagawa_product_eq : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.Corollaries_1.tamagawaProduct_1 := rfl

theorem SzpiroConjectureSharpProofQ.globally_minimal_eq : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.Corollaries_1.IsGloballyMinimal_1 := rfl

theorem SzpiroConjectureSharpProofQ.size_root_eq : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.Corollaries_1.sizeRoot_1 := rfl

theorem SzpiroConjectureSharpProofQ.integer_constant_eq : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.w_arith.ExplicitConstantsForm_1.integerConstant_1 := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.w_arith.ExplicitConstantsForm_1.integerConstant_1
  rw [SzpiroConjectureSharpProofQ.abc_tower_eq]

theorem SzpiroConjectureSharpProofQ.ogg_values_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.Corollaries_1.ConductorCount_1.oggValues_1 := by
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
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem SzpiroConjectureSharpProofQ.period_quadratic_expansion : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.Corollaries_1.ConductorCount_1.conductorExponent_1 := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.Corollaries_1.ConductorCount_1.conductorExponent_1
  rw [SzpiroConjectureSharpProofQ.ogg_values_eq]

theorem SzpiroConjectureSharpProofQ.conductor_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.Corollaries_1.ConductorCount_1.conductor_1 := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.Corollaries_1.ConductorCount_1.conductor_1
  first
    | (rw [SzpiroConjectureSharpProofQ.period_quadratic_expansion]; done)
    | (rw [SzpiroConjectureSharpProofQ.period_quadratic_expansion]; rfl)

theorem SzpiroConjectureSharpProofQ.sta_101 : SzpiroConjectureSharp.OverRationals =
    (type_of% @w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1.OverRationals_1) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [SzpiroConjectureSharpProofQ.conductor_eq, SzpiroConjectureSharpProofQ.integer_constant_eq, SzpiroConjectureSharpProofQ.size_root_eq, SzpiroConjectureSharpProofQ.globally_minimal_eq,
        SzpiroConjectureSharpProofQ.faltings_height_int_eq, SzpiroConjectureSharpProofQ.tamagawa_product_eq]; done)
    | (rw [SzpiroConjectureSharpProofQ.conductor_eq, SzpiroConjectureSharpProofQ.integer_constant_eq, SzpiroConjectureSharpProofQ.size_root_eq, SzpiroConjectureSharpProofQ.globally_minimal_eq,
        SzpiroConjectureSharpProofQ.faltings_height_int_eq, SzpiroConjectureSharpProofQ.tamagawa_product_eq]; rfl)

theorem SzpiroConjectureSharpProofQ.statement_proved_2 : SzpiroConjectureSharp.OverRationals :=
  SzpiroConjectureSharpProofQ.sta_101.mpr @w_arith.siegel_family_valued_extension_condition.SzpiroConjectureSharp_1.OverRationals_1
