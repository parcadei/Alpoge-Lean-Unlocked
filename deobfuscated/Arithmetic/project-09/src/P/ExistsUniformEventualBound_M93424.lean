import P.UniversalParameterEstimate_M85528
import P.FiniteTypeFieldCondition_M97067
import P.TangentEqZeroOfEtale_M32712
import P.ExistsCountableCompatibleExtension_M05805
import P.TotalDegreePderivLeOfLeSucc_M79966
import P.MultidegreeRename_M76852
import P.ExistsCountableCompatibleExtension_M02271
import P.BasicPolynomialHypothesis_M54136
import P.ExistsBoundedCounterexampleCondition_M53597
import P.NumberFieldPolynomialBoundHolds_M00629
import P.NumberFieldMultivariateBound_M66247
import P.PolynomialHeightConditionHolds_M91367
import P.ExistsPositiveIntegerOfNoCommonZero_M90539
import P.MvPolynomialNumberFieldProperty_M88949
import P.NumberFieldFormCondition_M28909
import P.PolynomialSolutionConditionHolds_M39824
import P.ComputableNatMul_M31781
import P.SystemTransportOfRename_M98576
import P.AffineRatioHeightNonneg_M06597
import P.NumberFieldCondition_M01318
import P.NumberFieldFormEstimate_M48820
import P.LogAbsDiscriminantNonneg_M19573
import P.ValuationIntegralityOfPlaceBound_M06028

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open V V.ValuationIntegralityCriterion

theorem uniform_bound_of_galois_measure : ExplicitInequalities_1 := fun evaluation_at_injective_places 𝒟 e B C h =>
  polynomial_solution_condition_holds polynomial_height_condition_holds_1 (number_field_form_condition (mv_polynomial_number_field_property exists_positive_integer_of_no_common_zero)) evaluation_at_injective_places 𝒟 e B C
    (number_field_multivariate_bound_2 finite_type_field_condition coordinate_reconstruction dual_extension_by_pderiv_1 multivariate_polynomial_condition_30 number_field_polynomial_height_condition mixed_polynomial_evaluation_1
      (number_field_polynomial_bound_holds_2 basic_polynomial_hypothesis_1 exists_bounded_vanishing_polynomial_1) evaluation_at_injective_places 𝒟 e B C h)

theorem number_field_polynomial_criterion_26 : exists_uniform_place_bound_of_admissible_error :=
  galois_estimate_of_euler number_field_polynomial_condition_93 algebraic_coefficient_condition_1 number_field_condition_46 number_field_form_estimate number_field_multivariate_estimate
    (arithmetic_polynomial_bound_holds_2 exists_independent_linear_projections exit) number_field_polynomial_condition_holds_4 number_field_polynomial_condition_holds_11

theorem exists_uniform_eventual_bound (h : admissible_error_bound Set.univ fun C L => C * (1 + L)) : Uniform_1 :=
  valuation_descent_of_reduction uniform_bound_of_galois_measure number_field_polynomial_criterion_26 h

theorem height_bound_of_log_estimate (h : ∀ d, admissible_error_bound {d} fun C L => L + C) : weighted_order_bound :=
  sharp_abc_reduction uniform_bound_of_galois_measure number_field_polynomial_criterion_26 h

theorem polynomial_and_dedekind_conditions_of_lifting (h : NumberFieldPolynomials_2.number_field_polynomial_condition_19) : residue_model_polynomial_vector_condition :=
  polynomial_system_of_valuation_bounds uniform_bound_of_galois_measure universal_parameter_estimate coefficient_condition_of_polynomial_system h

theorem all_degrees_of_uniform_polynomial_bound {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : uniform_place_evaluation_bound True Set.univ e (fun n _ => B n) C) :
    AllDegreesForm_1 :=
  all_degrees_of_uniform_bound uniform_bound_of_galois_measure h

end w_arith.witt_homogeneous_certificate
