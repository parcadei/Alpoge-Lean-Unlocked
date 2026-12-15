import Statements.FueterPolyaExplicit
import P.DerivationPolynomialRelation_M12871

theorem FueterPolyaExplicitProof.definitions_eq_2 :
    @FueterPolyaExplicit.Arithmetic.Deduction.RationalValues.InjectiveFrom = @_root_.w_arith.Deduction_1.RationalValues_1.InjectiveFrom_1 :=
  rfl

theorem FueterPolyaExplicitProof.sta_101 : FueterPolyaExplicit.Statement = (type_of% @w_arith.Deduction_1.RationalValues_1.Statement_4) :=
  congrFun FueterPolyaExplicitProof.definitions_eq_2 421

theorem FueterPolyaExplicitProof.statement_proved_2 : FueterPolyaExplicit.Statement :=
  FueterPolyaExplicitProof.sta_101.mpr w_arith.Deduction_1.RationalValues_1.Statement_4
