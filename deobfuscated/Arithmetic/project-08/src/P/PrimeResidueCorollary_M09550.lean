module
public import P.ModularResidueValue_M31420
public import P.NormThetaTerm_M05802
public import P.NormThetaTerm_M90716
public import P.WeightedResidueErrorBound_M83402
public import P.InverseSqrtProductBound_M98050
public import P.LocalSqErrorCutoffEstimate_M38203
public import P.TwistedGaussianSumBound_M88542
public import P.GenusSizeLe_M05521
public import P.HundredLeOfDegreeBound_M12127

@[expose] public section

namespace Corollaries_1

open w_arith.Variants_1.is_surjective_mod_prime

theorem prime_residue_corollary : Corollaries_1.weierstrass_reduction_condition :=
  real_prime_residue_bound
    (modular_prime_relation_holds prime_residue_criterion_15 modular_square_sum_estimate finite_residue_criterion_1)
    (prime_congruence_criterion prime_modulus_criterion complex_integral_criterion modular_square_sum_estimate)

end Corollaries_1
