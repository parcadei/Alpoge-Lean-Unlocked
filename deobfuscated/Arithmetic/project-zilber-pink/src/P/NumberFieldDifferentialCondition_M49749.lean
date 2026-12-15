import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsPeriodicLatticeConstants_M56506
import P.ExistsPeriodicLatticeWeights_M26144
import P.ExistsCompletedFunction_M32351
import P.EntireEqOfEqRightHalfPlane_M12218

namespace Deduction_1

theorem number_field_differential_condition_2 : completed_function_growth_condition := by
  intro K _ _ c ξ hξ h_loc_10689
  obtain ⟨h_loc_13854, h_loc_7967, h_arg_14150, -, -, ⟨C, hC⟩, -⟩ := graded_family_bound_2.exists_completed_function c
  have h : ξ = h_loc_13854 := graded_family_bound_2.entire_eq_of_eq_right_half_plane hξ h_loc_7967 fun s hs ↦ by rw [h_loc_10689 s hs, h_arg_14150 s hs]
  exact ⟨C, fun s ↦ h ▸ hC s⟩

end Deduction_1
