import Statements.SkolemProblem
import P.ComputableExtensionDegreeBudget_M59839
import P.Tower_M72402
import P.SkolemZerosPeriodic_M44661
import P.PositivitySimple_M89629
import P.FilteredModelLiftSup_M76209

set_option smartUnfolding false in
theorem SkolemProblemProof.definitions_eq_2 :
    @SkolemProblem.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recStep = @_root_.w_arith.Roth_1.Subspace_1.recStep_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeq = @_root_.w_arith.Roth_1.Subspace_1.recSeq_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemBound = @_root_.w_arith.Roth_1.Subspace_1.SkolemBound_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recSeqList = @_root_.w_arith.Roth_1.Subspace_1.recSeqList_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemDecidable = @_root_.w_arith.Roth_1.Subspace_1.SkolemDecidable_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZeroSet = @_root_.w_arith.Roth_1.Subspace_1.SkolemZeroSet_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsLinearRecurrence = @_root_.w_arith.Roth_1.Subspace_1.IsLinearRecurrence_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceCharPoly = @_root_.w_arith.Roth_1.Subspace_1.recurrenceCharPoly_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleRecurrence = @_root_.w_arith.Roth_1.Subspace_1.IsSimpleRecurrence_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.torsionBound = @_root_.w_arith.Roth_1.Subspace_1.torsionBound_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.ZerosPeriodicFrom = @_root_.w_arith.Roth_1.Subspace_1.ZerosPeriodicFrom_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemPeriod = @_root_.w_arith.Roth_1.Subspace_1.skolemPeriod_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.SkolemZerosPeriodic = @_root_.w_arith.Roth_1.Subspace_1.SkolemZerosPeriodic_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.skolemExplicit = @_root_.w_arith.Roth_1.Subspace_1.skolemExplicit_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityThresholdWith = @_root_.w_arith.Roth_1.Subspace_1.PositivityThresholdWith_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.PositivityFiniteWith = @_root_.w_arith.Roth_1.Subspace_1.PositivityFiniteWith_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.recurrenceStep = @_root_.w_arith.Roth_1.Subspace_1.recurrenceStep_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.listRecurrence = @_root_.w_arith.Roth_1.Subspace_1.listRecurrence_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.IsSimpleList = @_root_.w_arith.Roth_1.Subspace_1.IsSimpleList_1 ∧
    @SkolemProblem.Arithmetic.Roth.Subspace.signsExplicit = @_root_.w_arith.Roth_1.Subspace_1.signsExplicit_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SkolemProblemProof.sta_101 :
    SkolemProblem.Statement = ((type_of% @w_arith.Roth_1.Subspace_1.skolem_decidable) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.skolem_zero_set) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.skolem_bound_explicit) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.computable_skolem_explicit) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.positivitySimple_1) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.skolem_zeros_periodic) ∧
      (type_of% @w_arith.Roth_1.Subspace_1.explicit_positivity_bounds)) :=
  rfl

theorem SkolemProblemProof.statement_proved_2 : SkolemProblem.Statement :=
  ⟨@w_arith.Roth_1.Subspace_1.skolem_decidable,
    @w_arith.Roth_1.Subspace_1.skolem_zero_set,
    @w_arith.Roth_1.Subspace_1.skolem_bound_explicit,
    @w_arith.Roth_1.Subspace_1.computable_skolem_explicit,
    @w_arith.Roth_1.Subspace_1.positivitySimple_1,
    @w_arith.Roth_1.Subspace_1.skolem_zeros_periodic,
    @w_arith.Roth_1.Subspace_1.explicit_positivity_bounds⟩
