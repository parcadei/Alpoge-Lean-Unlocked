module
public import P.NumberFieldHeight_M96927

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

theorem ideal_arithmetic_bound : uniform_ideal_bound_1 := by
  intro hB K _ _ a i
  rw [hB.1 K (a ^ i), hB.1 K a, Height.logHeight₁_zpow, Nat.cast_natAbs,
     Int.cast_abs, mul_div_assoc]

end w_arith.Roth_1.Subspace_1
