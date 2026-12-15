import P.AnalyticLocalSection_M94713
import P.PolynomialAtlasHypotheses_M01588

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem prime_ideal_of_normalized_moments : NormalizedMomentBounds → analytic_relation_condition := fun h N c k _ G κ x h0 d =>
  object_condition.pol_102 G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end ProjectiveVarieties_1
