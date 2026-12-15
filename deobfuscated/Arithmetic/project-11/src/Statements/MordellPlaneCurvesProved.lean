import Statements.MordellPlaneCurves
import P.Statement_M09518

theorem MordellPlaneCurvesProof.definitions_eq_2 :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.w_arith.PlaneModel_1.Alg_100 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.w_arith.PlaneModel_1.Place_1 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.w_arith.PlaneModel_1.Genus_1 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.w_arith.PlaneModel_1.HasLargeHeight_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MordellPlaneCurvesProof.sta_101 :
    MordellPlaneCurves.Statement = (type_of% @ExplicitBounds_1.ArithmeticCoordinates.Statement_5) :=
  rfl

theorem MordellPlaneCurvesProof.statement_proved_2 : MordellPlaneCurves.Statement :=
  @ExplicitBounds_1.ArithmeticCoordinates.Statement_5
