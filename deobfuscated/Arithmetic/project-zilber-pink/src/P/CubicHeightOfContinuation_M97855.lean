import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ErhDirichletSeriesCondition_M14008
import P.ExtendedRhDirichletSeriesCondition_M54508
import P.NumberFieldDifferentialCondition_M49749
import P.ErhDirichletSeriesCondition_M38374

namespace Deduction_1

theorem cubic_height_of_continuation (h₁ : dirichlet_continuation_condition) (h₂ : Statement_3) : CubicSplittingHeightData :=
  ⟨h₁, h₂, erh_dirichlet_series_condition_1, extended_rh_dirichlet_series_condition, number_field_differential_condition_2, erh_dirichlet_series_condition⟩

end Deduction_1
