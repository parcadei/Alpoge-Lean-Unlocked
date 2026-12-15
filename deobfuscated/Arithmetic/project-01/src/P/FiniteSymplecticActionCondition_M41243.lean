import P.ArithmeticConditionOfSymplecticShift_M17433
import P.ZeroFamilyAdmissible_M37779

namespace w_arith.AbelianHeights_1

theorem finite_symplectic_action_condition_2 : w_arith.exists_symplectic_action_with_shift.Core.finite_family_finiteness_condition :=
  fun ι κ φ _ _ _ n s k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ⟨w_arith.E.constantZero_1 k, w_arith.E.constantZero_1 k, w_arith.zero_family_admissible ι κ φ n s k h₁ h₂ h₃ h₄ h₅ h₆⟩

theorem arithmetic_condition_holds : number_field_arithmetic_condition_5 :=
  arithmetic_condition_of_symplectic_shift finite_symplectic_action_condition_2

end w_arith.AbelianHeights_1
