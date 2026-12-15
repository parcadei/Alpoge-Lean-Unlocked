module
public import P.WeierstrassConditionHolds_M56077
public import P.ExistsPeriodEndomorphism_M47382
public import P.SharpSzpiroConjectureHolds_M47446
public import P.WeierstrassDedekindProperty_M60338
public import P.FiniteSetConditionHolds_M85204

@[expose] public section

namespace Corollaries_1

theorem sharp_szpiro_1 : sharp_szpiro_conjecture :=
  weierstrass_dedekind_property finite_set_condition_holds_3

theorem serre_uniformity : torsion_basis_product_formula :=
  have hu := weierstrass_condition_of_lseries
  have hf := sharp_szpiro_conjecture_holds_1
  have hg := weierstrass_condition_holds_1 hf
  have hn := serre_uniformity_bound_holds hf
  have hb := period_uniformization_of_szpiro_and_auxiliaries hu
    (meromorphic_uniformization_condition_holds hg hn weierstrass_meromorphic_condition_holds_1) complex_period_estimate
    sharp_szpiro_1
  have hc := weierstrass_prime_meromorphic_property hb
    (weierstrass_meromorphic_independence hu hg hn meromorphic_linear_independence)
  weierstrass_prime_lattice_property weierstrass_reduction_condition_holds_5
    (weierstrass_integrality_property is_algebraic_of_finite_stable_set) prime_residue_arithmetic hc

end Corollaries_1
