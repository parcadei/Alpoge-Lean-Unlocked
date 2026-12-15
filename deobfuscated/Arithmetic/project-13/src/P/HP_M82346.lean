import P.WittConstantCoeff_M58419
import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.NumberFieldPolynomialData
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def hP_1 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement_1.ht (P.coeff m)
end

end w_arith.NumberFieldPolynomialData
