module
public import P.DegreeGrowthBound_M10391

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def matrix_substitution_1 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F

end w_arith.Roth_1
