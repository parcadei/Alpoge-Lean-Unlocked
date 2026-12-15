import P.AbsNormCodifferentEqInvAbsDiscr_M28942
import P.ExistsIntOfFinrankOne_M46470

namespace w_arith.AllDegreesForm_1
open Module

theorem integer_ring_property_1 : integer_ring_height_condition := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact exists_integral_product_basis (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact exists_integer_pair_basis wide reduced h

end w_arith.AllDegreesForm_1
