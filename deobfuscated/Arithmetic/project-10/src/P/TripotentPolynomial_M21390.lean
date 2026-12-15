import P.ExistsMonicDivisionDegreeBound_M40876

namespace w_arith.D
open Polynomial

noncomputable def tripotent_polynomial_1 : (OrthogonalTripotentDecomposition ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def polynomial_substitution_condition_14 : Prop := Data_1 3 2 tripotent_polynomial_1 1 0 0

end w_arith.D
