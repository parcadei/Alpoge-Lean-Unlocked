module
public import P.HeightMap_M74131
public import P.AlgOfSizeMono_M98041
public import P.AlgOfSizeOne_M52924
public import P.ExistsAlgClosedValuationExtension_M58325
public import P.PolynomialParameterBoundOfPowLe_M81374
public import P.AlgOfSizeMono_M52393
public import P.ResidueCongrMul_M67842
public import P.EffectiveFormBoundMono_M68179
public import P.EffectiveFormBoundMono_M08154
public import P.EffectiveFormBoundMono_M37853
public import P.BoundedExtensionConditionHolds_M42768
public import P.HeightLeOfSumBounds_M56517
public import P.DegreeHeightOfRationalSolution_M03244

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomialTheory
open w_arith.V.EffectiveHeightBounds.Moc_101

structure ModelLiftingPrinciples : Prop where
  minpoly : minpoly_coeff_height_bound_1
  tower_1 : polynomial_evaluation_condition_6
  number_field_extension_data : num_104
  pole : number_field_polynomial_condition_of_contraction
  sum : arithmetic_degree_condition_4
  triple_place_family_bound_lt_tower : finite_log_bound_of_estimate
  minimal_polynomial_condition_11 : polynomial_evaluation_of_finite_log_bound
  frames : algebraic_coordinate_condition_2
  quot : finite_log_arithmetic_polynomial_condition
  valuation_monomial_lt_comparison : uniform_growth_of_polynomial_lift
  field : bounded_extension_condition_1
  number_field_polynomial_condition_33 : arithmetic_coordinate_property
  height_bound_of_error_estimate : arithmetic_specialization_condition_2

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  minpoly := number_field_minpoly_criterion_1
  tower_1 := polynomial_evaluation
  number_field_extension_data := num_102
  pole := polynomial_field_bound_2
  sum := ideal_polynomial_estimate
  triple_place_family_bound_lt_tower := log_exp_polynomial_bound
  minimal_polynomial_condition_11 := arithmetic_polynomial_bound_holds_5
  frames := algebraic_coordinate_condition_holds
  quot := arithmetic_polynomial_condition_holds_8
  valuation_monomial_lt_comparison := number_field_polynomial_condition_31
  field := bounded_extension_condition_holds
  number_field_polynomial_condition_33 := arithmetic_coordinate_property_holds
  height_bound_of_error_estimate := degree_height_of_rational_solution

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomialTheory
