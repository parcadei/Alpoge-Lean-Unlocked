import P.ArithmeticPolynomialPrinciple_M18308
import P.BombieriLangHeightConjectureHolds_M88644
import P.IntegralDifferentialBasis_M35486
import P.PrimeValuationConditionHolds_M29617

namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open w_arith.V.EffectiveForm_1 AbcStatement_1

theorem dedekind_growth_tower_five : dedekind_growth_condition fun g => tower_1 5 (10 ^ 8 * (g + 1) ^ 3) :=
  prime_valuation_condition_holds_3 bombieri_lang_height_conjecture_holds_1 _ (Corollaries_1.ArithmeticBasis_1.valuation_restriction_holds bombieri_lang_height_conjecture_holds_1 _ w_arith.V.number_field_polynomial_2.arithmetic_polynomial_principle.1)

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
