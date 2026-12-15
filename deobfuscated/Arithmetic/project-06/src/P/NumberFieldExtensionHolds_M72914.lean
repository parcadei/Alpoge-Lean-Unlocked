import P.ExistsValuationAdaptedCoordinates_M37040
import P.RootHeightLe_M87598

namespace w_arith.IntegralPoints_1

theorem number_field_extension_holds : specialized_root_height_bound := by
  intro n F _ _ A t L hA _ hL ht
  have h0 : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) (hL 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (PlaneModel_1.root_height_le_1 hA hL ht).trans ?_
  nlinarith

end w_arith.IntegralPoints_1
