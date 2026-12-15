import Mathlib
import P.ExistsPrimeOverDiscriminantDivisor_M64954
import P.PrimeIdealCountLtPower_M45138

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F

theorem joint_observable_filtration_1 : joint_observable_filtration := by
  intro F _ _ lam L _ _ _ ι
  exact ⟨PrimePowerArithmetic.exists_prime_over_discriminant_divisor F lam L ι, PrimePowerArithmetic.eventually_exists_finite_sup F lam⟩

end residue_matrix_condition_6.F
