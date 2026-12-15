import Statements.AbcInequalityRationals
import P.UniformCardinalityBoundForPrimeResidue_M51623

set_option smartUnfolding false in
theorem AbcInequalityRationalsProof.definitions_eq_2 :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.AbcStatement_1.naturalRadical_1 ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.AbcStatement_1.NaturalInequalityAt_1 ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.AbcStatement_1.AbcInequality_1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem AbcInequalityRationalsProof.sta_101 :
    AbcInequalityRationals.Statement = (type_of% w_arith.abc_inequality) :=
  rfl

theorem AbcInequalityRationalsProof.statement_proved_2 : AbcInequalityRationals.Statement :=
  w_arith.abc_inequality
