import P.ReductionAndAtlasHypotheses_M18148
import P.PolynomialSystemOfJacobianNeZero_M85580

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem valuation_integral_of_reduction : ReductionAndAtlasHypotheses → mem_base_ring_of_valuation_tests := fun _ _ _ _ _ _ _ _ _ _ q h => IntegralValuation_2.mem_range_of_mem_all_dvr q h

end ProjectiveVarieties_1
