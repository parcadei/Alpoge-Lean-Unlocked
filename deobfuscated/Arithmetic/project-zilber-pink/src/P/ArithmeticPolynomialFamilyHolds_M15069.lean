import P.LogResidueNormAndArithmeticBounds_M47644

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial

theorem arithmetic_polynomial_family_holds : arithmetic_polynomial_family := by
  intro R S _ _ f r K G s₀ n₀ M i
  fin_cases i <;>
    simp [witt_lift_of_bivariate_polynomial, map_sub, map_mul, map_add, map_pow, map_prod, map_C, map_X, map_rename]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
