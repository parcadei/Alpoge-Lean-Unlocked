import Statements.AbcInequalityFields
import P.FixedDegreeInequality_M30189
import P.ModelLiftingPrinciples_M23062
import P.RelativeBoundsAndRelativeAbc_M26645
import P.SharpInequalityAllDegreesOfRelativeAbc_M79240

set_option smartUnfolding false in
theorem EffectiveFaltingsProof.definitions_eq_2 :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.AbcStatement_1.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.AbcStatement_1.logarithmicRadical_1 ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.AbcStatement_1.tower_1 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.AbcStatement_1.SharpInequalityAt_1 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.AbcStatement_1.SharpInequalityAllDegrees_1 ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.w_arith.FixedDegree_1.SharpInequalityFixedDegree_1 ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.w_arith.AllDegreesForm_1.Bounded_1.InequalityFixedDegree_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EffectiveFaltingsProof.sta_101 :
    AbcInequalityFields.Statement = ((type_of% (w_arith.RelativeForm_1.sharp_inequality_all_degrees_of_relative_abc w_arith.RelativeForm_1.relative_abc_condition_holds)) ∧
      (type_of% w_arith.FixedDegree_1.sharp_fixed_degree_inequality) ∧
      (type_of% w_arith.AllDegreesForm_1.Bounded_1.fixed_degree_inequality)) :=
  rfl

theorem EffectiveFaltingsProof.statement_proved_2 : AbcInequalityFields.Statement :=
  ⟨(w_arith.RelativeForm_1.sharp_inequality_all_degrees_of_relative_abc w_arith.RelativeForm_1.relative_abc_condition_holds),
    w_arith.FixedDegree_1.sharp_fixed_degree_inequality,
    w_arith.AllDegreesForm_1.Bounded_1.fixed_degree_inequality⟩
