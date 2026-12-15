module
public import P.XDenominator_M12001
public import P.PolynomialPrimeConditionOfBounds_M68243

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 four_term_relation

def arithmetic_property : Prop := prime_count_hypothesis → uniform_nontorsion_height_lower_bound → polynomial_prime_factor_condition_1

def arithmetic_assumption : Prop := exists_square_den_and_integral_scaled_y → prime_count_hypothesis → polynomial_prime_support_condition

end Corollaries_1
