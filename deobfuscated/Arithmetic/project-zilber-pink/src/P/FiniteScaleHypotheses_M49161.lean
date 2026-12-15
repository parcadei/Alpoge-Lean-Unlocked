import P.ConjugateProjectorIntertwining_M95955
import P.BoundedCoefficientFamily_M75164

set_option autoImplicit false
namespace PolynomialMethods_1

structure FiniteScaleHypotheses : Prop where
  exists_iterate_stable_prime_subset : finite_scale_index.CompatibleThresholdExtension
  st : finite_scale_index.subfield_descent
  mem_of_iterate_smul_relation : finite_scale_index.theta_locus_cardinality_criterion
  alg : finite_scale_index.alg_of_size_of_invariant_siegel_quot
  base : finite_scale_index.absolute_value_hypothesis
  as : finite_scale_index.holds_for_admissible_forms
  sum_range_mul_projector : finite_scale_index.local_approximation_bound
  count : finite_scale_index.differential_field_condition_15

end PolynomialMethods_1
