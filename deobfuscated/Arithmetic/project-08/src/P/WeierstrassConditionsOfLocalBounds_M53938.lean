import P.WeierstrassOfDedekindConditions_M18791
import P.ExistsSamePowerClassesGenerated_M66209
import P.PowDvdOfMemSupSpan_M32285
import P.WeierstrassCharacterConditionHolds_M36693
import P.ExistsKernelRelation_M13272
import P.BaseEstimateOfNormTransform_M82606
import P.WeierstrassReductionConditionHolds_M46375
import P.EllipticReductionConditionHolds_M29267
import P.WeierstrassReductionHypothesisHolds_M31266
import P.SemilinearDegreeTransfer_M75244
import P.InvariantSpanOfBoundedGenerators_M55179
import P.DedekindCurveCriterion_M58090
import P.FinitePlacePropertyOfCurveConditions_M36922
import P.ExistsCommonNumberField_M01411
import P.IntEqOfBoundedCastEq_M94681
import P.ResidueCharacterAdd_M13552
import P.PrimeResidueCorollary_M09550
import P.WeierstrassDedekindCriterion_M73530
import P.DedekindCurveRelation_M99686
import P.DedekindCurveBound_M87515
import P.DedekindCurveReduction_M93859
import P.LogHeightNatCastLeFinrankMulLog_M29282
import P.ExistsLtwoCoordinate_M58755

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1

theorem weierstrass_conditions_of_local_bounds (h_arg_8501 : serre_uniformity_4) (h_loc_10724 : serre_uniformity_question_3) (h_arg_1597 : torsion_basis_product_formula)
    (h_arg_6990 : serre_uniformity_question_1) (h_arg_3259 : serre_uniformity_statement) :
    global_weierstrass_condition ∧ dedekind_elliptic_condition ∧ weierstrass_prime_bound_of_discriminant :=
  weierstrass_of_dedekind_conditions exists_modular_weight_for_selected_indices exists_weil_representation_of_prime_ge_five weierstrass_character_condition_holds discriminant_finset_property
    modular_form_nonarchimedean_bound weierstrass_reduction_condition_holds_1 elliptic_reduction_condition_holds weierstrass_reduction_hypothesis_holds_1 dedekind_weierstrass_condition_holds_2
    dedekind_weierstrass_condition_holds_3 dedekind_curve_criterion_1 dedekind_weierstrass_estimate_6 integral_weierstrass_model_exists prime_residue_criterion_11
    prime_character_property prime_residue_corollary weierstrass_dedekind_criterion_2 dedekind_curve_relation
    dedekind_curve_bound_1 dedekind_curve_reduction modular_form_estimates_hold h_arg_8501 h_loc_10724 h_arg_1597 h_arg_6990 h_arg_3259

theorem field_property_of_serre_uniformity (h_arg_8501 : serre_uniformity_4) (h_loc_10724 : serre_uniformity_question_3) (h_arg_1597 : torsion_basis_product_formula)
    (h_arg_6990 : serre_uniformity_question_1) (h_arg_3259 : serre_uniformity_statement) : global_weierstrass_condition :=
  (weierstrass_conditions_of_local_bounds h_arg_8501 h_loc_10724 h_arg_1597 h_arg_6990 h_arg_3259).1

theorem elliptic_bound_of_serre_uniformity (h_arg_8501 : serre_uniformity_4) (h_loc_10724 : serre_uniformity_question_3) (h_arg_1597 : torsion_basis_product_formula)
    (h_arg_6990 : serre_uniformity_question_1) (h_arg_3259 : serre_uniformity_statement) : dedekind_elliptic_condition :=
  (weierstrass_conditions_of_local_bounds h_arg_8501 h_loc_10724 h_arg_1597 h_arg_6990 h_arg_3259).2.1

theorem elliptic_property_of_serre_uniformity (h_arg_8501 : serre_uniformity_4) (h_loc_10724 : serre_uniformity_question_3) (h_arg_1597 : torsion_basis_product_formula)
    (h_arg_6990 : serre_uniformity_question_1) (h_arg_3259 : serre_uniformity_statement) : weierstrass_prime_bound_of_discriminant :=
  (weierstrass_conditions_of_local_bounds h_arg_8501 h_loc_10724 h_arg_1597 h_arg_6990 h_arg_3259).2.2

theorem prime_property_of_serre_uniformity (h_arg_1597 : torsion_basis_product_formula) : elliptic_prime_condition_3 :=
  weierstrass_prime_criterion_6 h_arg_1597

end w_arith.Variants_1.is_surjective_mod_prime
