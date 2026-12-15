import P.AnalyticGroupCoordinatesAtOne_M68290
import P.PrimeSpecializationOfUniformizer_M62767
set_option autoImplicit false
namespace ProjectiveVarieties_1.G

theorem valuation_bound_of_valued_polynomial : ValuedPolynomialConditions → eval_valuation_strict_comparison := fun o _ _ _ _ _ _ O z w u D f exists_monic_division_degree_bound un hu =>
  polynomial_jacobian_condition_1.prime_specialization_of_uniformizer o.exists_homogeneous_of_bounded_polynomial o.aev_100 O z w u D f exists_monic_division_degree_bound un hu

end ProjectiveVarieties_1.G
