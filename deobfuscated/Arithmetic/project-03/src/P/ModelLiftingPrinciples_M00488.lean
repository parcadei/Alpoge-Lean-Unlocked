import P.ModelLiftingPrinciples_M81673
import P.DedekindPrimeCriterion_M25203
import P.ValuationProperty_M38584
import P.SmoothLocalCoordinatesExist_M75612
import P.NumberRingFactorizationHolds_M91086
import P.RegularOnSmul_M93059
import P.DirectionalValuationBoundOfTop_M69471
import P.ClassGroupFinite_M78201
import P.LinearIndependentScalarTower_M61248
import P.RegularOnOfRegularAtSmoothPlaces_M95343
import P.RealLogarithmBound_M24658
import P.CombineIterateBounds_M91593
import P.DedekindLogBound_M35866
import P.DirectionalValuationBoundOfTop_M68074
import P.AffineFunctionFieldProperty_M81376
import P.DedekindArithmeticConditionHolds_M45502
import P.NumberFieldDedekindCriterion_M95245
import P.DedekindIdealBoundHolds_M78885

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1.Neron_1

theorem model_lifting_principles : ModelLiftingPrinciples where
  base_change_of_pullback := dedekind_prime_criterion
  proper := valuation_property
  localRing_1 := dedekind_ideal_condition_holds_1
  exists_finsupp_finite_place_exponents := regular_on_of_regular_at_smooth_places
  exists_scalar_transform_of_homogeneous := number_field_dedekind_criterion_1
  up := number_ring_factorization_holds
  aeval_unramified_of_derivations_eq_zero := smooth_local_coordinates_exist
  inertia_action_of_finite_order := dedekind_arithmetic_condition_holds_3
  taylor := affine_function_field_property
  commutator_has_prime_power_order := dedekind_ideal_bound_holds
  auxiliary_identity_eq := dedekind_arithmetic_condition_holds_5
  degree := dedekind_ideal_estimate_holds
  down := dedekind_log_bound_1
  auxiliary_bivariate_family := class_group_finite
  theta := real_logarithm_bound
  smooth := dedekind_domain_criterion_1
  top := dedekind_intermediate_field_criterion

end w_arith.NatBounds.ArithmeticEstimates
