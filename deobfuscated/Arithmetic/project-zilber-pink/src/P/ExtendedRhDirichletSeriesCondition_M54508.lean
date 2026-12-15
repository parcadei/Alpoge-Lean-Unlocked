import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsPeriodicLatticeConstants_M56506
import P.ExistsPeriodicLatticeWeights_M26144
import P.ExistsCompletedFunction_M32351
import P.GradedFractionGenerators_M46155

namespace Deduction_1

theorem extended_rh_dirichlet_series_condition : ideal_character_series_continuation := by
  intro K _ _ c
  obtain ⟨ξ, hξ, h_loc_10689, hnp, -⟩ := graded_family_bound_2.exists_completed_function c
  exact ⟨⟨ξ, hξ, h_loc_10689, hnp⟩, graded_family_bound_2.exists_character_series_extension c⟩

end Deduction_1
