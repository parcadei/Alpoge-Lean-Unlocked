import P.AnalyticLocalSection_M94713
import P.ExistsBoundedIndexSpanningFamily_M58267

set_option autoImplicit false
namespace ProjectiveVarieties_1

theorem independent_triple_of_analytic_condition : polynomial_system_jacobian_and_base_change → IndependentTriple := fun gb N A E J _ _ _ _ _ _ G d hd => by
  obtain ⟨-, a, -, b⟩ := gb N A J G
  obtain ⟨u, n, u0, h⟩ := PolynomialScalarExtension_1.prime_specialization_of_uniformizer (gen G) (a d hd).1
  refine ⟨u, u0, fun L _ φ hφ k => ?_⟩
  rw [(b L φ).1, (b E (algebraMap A E)).1]
  exact (h L φ hφ k).trans (h E (algebraMap A E) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0) k).symm

end ProjectiveVarieties_1
