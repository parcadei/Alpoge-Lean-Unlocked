import Statements.UniformBombieriLang
import P.Count_M99965

theorem UniformBombieriLangProof.definitions_eq_2 :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.DynamicalSetting_1.Closed_1 ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.DynamicalSetting_1.Irred_1 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.UniformPoints_1.FieldPointFunctor.Lang_1 ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.Regular_1 ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.GeneralType_1 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.UniformBounds_1.GeneralPosition_1.CutOutInWeight_1 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.UniformBounds_1.GeneralPosition_1.Dominates_1 ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.UniformBounds_1.GeneralPosition_1.poi_100 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.UniformPoints_1.FieldPointFunctor.Uniformly_1 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.UniformPoints_1.FieldPointFunctor.Uniform_1 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.UniformPoints_1.FieldPointFunctor.Count_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UniformBombieriLangProof.sta_101 : UniformBombieriLang.Statement = ((type_of% @h_arg_5873.exists_uniform_eventual_bound) ∧ (type_of% @h_arg_5873.height_pair_log_bound) ∧ (type_of% @h_arg_5873.count_1)) :=
  rfl

theorem UniformBombieriLangProof.statement_proved_2 : UniformBombieriLang.Statement :=
  UniformBombieriLangProof.sta_101.mpr ⟨h_arg_5873.exists_uniform_eventual_bound, h_arg_5873.height_pair_log_bound, h_arg_5873.count_1⟩
