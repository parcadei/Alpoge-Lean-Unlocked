import P.EtaleSolution_M71087

section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)

end w_arith.arithmetic_scheme_condition_1
