module
public import P.WeierstrassBoundOfLocalEstimates_M64929
public import P.ExistsEmbeddingTensorRetraction_M23022
public import P.PrimeResidueProperty_M55055
public import P.PrimeResidueRelation_M54450
public import P.OnePointOrderMul_M90243
public import P.FinitePlaceEstimate_M74657
public import P.FgAdjoinAndIsTranscendenceBasis_M39113
public import P.MapCFourCubeNeCSixSq_M16392

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

theorem dedekind_curve_bound_1 : torsion_orbit_condition :=
  fun hlocal hbasis h_loc_2973 h_arg_4859 h_loc_25190 h_arg_2388 h_arg_5684 =>
    weierstrass_bound_of_local_estimates
      (good_reduction_condition_holds hlocal hbasis (weierstrass_reduction hbasis) prime_residue_property_12)
      finite_place_estimate_5
      (weierstrass_integrality_1 (integral_weierstrass_model_1 hbasis h_loc_2973)
        (weierstrass_reduction hbasis) prime_residue_relation h_arg_4859 h_loc_25190 h_arg_2388 h_arg_5684)

end w_arith.Variants_1.is_surjective_mod_prime
