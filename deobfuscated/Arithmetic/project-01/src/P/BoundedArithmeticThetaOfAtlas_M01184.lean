import P.IntegralValuationPresentation_M93984
import P.NormSqMulPowLeSumOfSquares_M95761

set_option autoImplicit false
namespace ProjectiveVarieties_1.B
theorem bounded_arithmetic_theta_of_atlas : ArithmeticAtlasHypotheses → BoundedArithmeticTheta := fun _ _ _ _ _ _ _ _ _ _ _ y f g H => complex_tuple_integrality_condition.prime_specialization_of_uniformizer y f g H
end ProjectiveVarieties_1.B
