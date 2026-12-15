module
public import P.MvPolynomialReductionCondition_M00728
public import P.EffectiveFormBoundMono_M09299
public import P.TermMemFiltrationOfLt_M07724
public import P.EffectiveFormBoundMono_M60910
public import P.AlgOfSizeMono_M70971
public import P.AlgOfSizeMono_M53326
public import P.EffectiveFormBoundMono_M66436
public import P.AlgOfSizeMono_M00890
public import P.AlgOfSizeMono_M07345
public import P.IteratedDerivationFinCons_M34614
public import P.EffectiveFormBoundMono_M17756
public import P.EffectiveFormBoundMono_M22923
public import P.AlgOfSizeMono_M00646
public import P.AlgOfSizeMono_M03954
public import P.EffectiveFormBoundMono_M46963
public import P.EffectiveFormBoundMono_M85862
public import P.AlgOfSizeMono_M27621

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds.MatrixImplicationChain.PlaneCurveAtInfinity

theorem matrix_polynomial_criterion : polynomial_family_of_lift := polynomial_size_principle

theorem polynomial_estimate_holds_2 : degree_condition_of_polynomial_reduction := linear_independence_polynomial_criterion

theorem polynomial_relation_corollary : multivariate_degree_of_theta_locus := polynomial_relation_holds_7

theorem polynomial_bound_corollary : polynomial_identity_of_lift_and_degree := polynomial_bound_holds_1

theorem multivariate_estimate_holds : polynomial_relation_of_lift_and_prime_abs := multivariate_polynomial_bound_1

theorem polynomial_elimination_condition_holds_6 : number_field_extension_of_elimination := polynomial_specialization_holds_2

theorem polynomial_criterion_holds_3 : height_condition_of_lift_and_prime_abs := prime_matrix_polynomial_estimate

theorem polynomial_degree_bound_holds_3 : polynomial_support_of_lift := polynomial_degree_bound_holds_4

theorem finite_field_family_holds : polynomial_relation_condition_3 := polynomial_relation_condition_holds_6

theorem polynomial_comparison_holds : coefficient_condition_of_degree_and_support := polynomial_elimination_condition_holds_5

theorem mvpoly_relation_holds : field_extension_of_theta_locus := polynomial_height_condition_holds_6

theorem polynomial_criterion_holds_1 : polynomial_expansion_of_lift := polynomial_evaluation_condition_holds_5

theorem polynomial_matrix_property_1 : multivariate_coefficient_bound := multivariate_polynomial_matrix_identity

theorem mvpoly_specialization_holds : polynomial_extension_of_lift := polynomial_independence_result

theorem height_polynomial_estimate : polynomial_elimination_of_lift := polynomial_growth_holds

theorem polynomial_reduction_condition_holds_3 : mv_polynomial_reduction_condition_1 := polynomial_reduction_theorem

theorem all : polynomial_family_of_lift ∧
    degree_condition_of_polynomial_reduction ∧
    multivariate_degree_of_theta_locus ∧
    polynomial_identity_of_lift_and_degree ∧
    polynomial_relation_of_lift_and_prime_abs ∧
    number_field_extension_of_elimination ∧
    height_condition_of_lift_and_prime_abs ∧
    polynomial_support_of_lift ∧
    polynomial_relation_condition_3 ∧
    coefficient_condition_of_degree_and_support ∧
    field_extension_of_theta_locus ∧
    polynomial_expansion_of_lift ∧
    multivariate_coefficient_bound ∧
    polynomial_extension_of_lift ∧
    polynomial_elimination_of_lift ∧
    mv_polynomial_reduction_condition_1 :=
  ⟨polynomial_size_principle,
    linear_independence_polynomial_criterion,
    polynomial_relation_holds_7,
    polynomial_bound_holds_1,
    multivariate_polynomial_bound_1,
    polynomial_specialization_holds_2,
    prime_matrix_polynomial_estimate,
    polynomial_degree_bound_holds_4,
    polynomial_relation_condition_holds_6,
    polynomial_elimination_condition_holds_5,
    polynomial_height_condition_holds_6,
    polynomial_evaluation_condition_holds_5,
    multivariate_polynomial_matrix_identity,
    polynomial_independence_result,
    polynomial_growth_holds,
    polynomial_reduction_theorem⟩

end w_arith.V.EffectiveHeightBounds.MatrixImplicationChain.PlaneCurveAtInfinity
