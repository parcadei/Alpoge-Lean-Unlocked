import P.PackingBoundLePowTwo_M98374
import P.HeightBoundMono_M01867

namespace w_arith.AbelianHeights_1.ComputableBounds_1

open w_arith.NatBounds.FiniteEnumeration_12 w_arith.AbelianHeights_1.RealPolynomialCoordinates

theorem genus_bound_le_arithmetic_growth {r : ℕ} (hr : 6 ≤ r) (g n : ℕ) :
    binary_growth_function g n ≤ ack_add_five r (g + n) :=
  (growth_le_ackermann g n).trans (ack_mono_left _ hr)

theorem parameter_bound_le_arithmetic_growth {r : ℕ} (hr : 16 ≤ r) (g n M d : ℕ) :
    recursive_parameter_bound g n M d ≤ ack_add_five r (g + n + M + d) :=
  (complexity_le_ack g n M d).trans (ack_mono_left _ hr)

end w_arith.AbelianHeights_1.ComputableBounds_1
