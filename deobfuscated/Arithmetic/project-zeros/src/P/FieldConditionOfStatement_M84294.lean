import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.ExistsIdealCharacterExtension_M58811
import P.IdealCharacterExtensionCondition_M77630

namespace Deduction_1

theorem field_condition_of_statement : Statement_3 → ideal_character_four_coordinate_condition := by
  intro h_loc_17024 K _ _ c
  obtain ⟨M, _, _, h⟩ := Deduction_1.IdealSeries.exists_ideal_character_extension_2 c
  exact Deduction_1.IdealSeries.ideal_character_extension_condition h_loc_17024 h

end Deduction_1
