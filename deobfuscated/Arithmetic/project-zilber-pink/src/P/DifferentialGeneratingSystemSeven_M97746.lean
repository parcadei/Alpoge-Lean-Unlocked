import P.DifferentialGeneratingSystem_M06210

namespace PolynomialMethods.J
def dominates_ackermann (F : Sc) : Prop := ∀ R, ack 7 R ≤ F R
theorem differential_generating_system_seven : DifferentialGeneratingSystem 7 0 dominates_ackermann := fun _ _ l R => (ack_le_bound 7 R).trans (l R)
def scalar_condition_1 (F : Sc) : Prop := ∀ R, ack 8 R ≤ F R
theorem differential_generating_system_2 : DifferentialGeneratingSystem 8 0 scalar_condition_1 := fun _ _ l R => (ack_le_bound 8 R).trans (l R)
def scalar_condition_2 (F : Sc) : Prop := ∀ R, ack 9 R ≤ F R
theorem differential_generating_system : DifferentialGeneratingSystem 9 0 scalar_condition_2 := fun _ _ l R => (ack_le_bound 9 R).trans (l R)
def scalar_condition (F : Sc) : Prop := ∀ R, ack 10 R ≤ F R
theorem differential_generating_system_1 : DifferentialGeneratingSystem 10 0 scalar_condition := fun _ _ l R => (ack_le_bound 10 R).trans (l R)
end PolynomialMethods.J
