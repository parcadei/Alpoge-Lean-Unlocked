import P.ErhDirichletSeriesCondition_M73338
import P.FieldConditionOfStatement_M84294
import P.Statement_M62342
import P.FourCoordinateRelation_M34183

namespace Deduction_1.Moc_101

theorem field_condition_of_extended_hypothesis (h : ExtendedRiemannHypothesis_1.Statement_3) : ExtendedRiemannHypothesis_1.ideal_character_four_coordinate_condition :=
  fun K _ _ c => Deduction_1.field_condition_of_statement h K (to_ideal_character_data c)

end Deduction_1.Moc_101
