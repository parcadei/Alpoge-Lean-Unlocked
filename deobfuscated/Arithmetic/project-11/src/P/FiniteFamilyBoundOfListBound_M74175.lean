import P.VanishingOfOppositeLinearForms_M23309

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open w_arith

def finite_family_finiteness_condition : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, DifferentialHypotheses ι κ φ n s k J₀ Q

end w_arith.exists_symplectic_action_with_shift.Core
