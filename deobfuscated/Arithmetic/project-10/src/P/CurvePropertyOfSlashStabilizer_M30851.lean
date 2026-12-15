module
public import P.CurvePolynomialConditionOfMatrixGroup_M77323
public import P.CurveCoordinateConditionHolds_M18795
public import P.WeierstrassPrimeMatrixIdentity_M48220
public import P.WeierstrassModularTransformation_M14229
public import P.ResidueMatrixCondition_M66728
public import P.WeierstrassModularMatrixIdentity_M81898
public import P.FourierCoefficientsVanish_M58220
public import P.FinitePrimeResidueCriterion_M82548
public import P.ModularMatrixBound_M52311
public import P.PrimeResidueTransformCondition_M06969
public import P.LiftDifferentialSumEq_M99058
public import P.WeightedHomogeneousBinaryMonomial_M35279
public import P.ModularMatrixResidueCriterion_M79105
public import P.ExistsFixedSlTriple_M92189
public import P.WeierstrassTwistedSeriesFormula_M19319
public import P.CurveMultivariateProperty_M59842
public import P.LevelRpowBound_M17399

@[expose] public section

namespace Corollaries_1

theorem curve_property_of_slash_stabilizer (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_11929 : gamma_zero_prime_power_coset_permutation)
    (h_loc_9444 : prime_dvd_level_of_coeff_recurrence) (h_arg_2313 : level_slash_stabilizer_condition) : weierstrass_height_condition_4 :=
  have h_loc_21843 := weierstrass_prime_matrix_identity curve_polynomial_condition_of_matrix_group curve_coordinate_condition_holds h_arg_11929
  have h_loc_7730 := weierstrass_modular_transformation curve_polynomial_condition_of_matrix_group curve_coordinate_condition_holds
  have hType := weierstrass_modular_matrix_identity residue_matrix_condition_3
  have h_loc_19095 := prime_residue_transform_condition prime_continuity_criterion finite_prime_residue_criterion
    modular_matrix_bound_1 hType
  weierstrass_twisted_series_formula h_arg_5855 h_loc_21843 h_loc_7730 residue_matrix_condition_3
    (weierstrass_polynomial_differential_identity hType h_loc_19095 h_loc_21843 h_loc_7730 h_loc_9444 curve_polynomial_condition_of_matrix_group
      curve_coordinate_condition_holds)
    (weierstrass_polynomial_specialization (weierstrass_polynomial_derivative_formula h_arg_2313) modular_matrix_residue_criterion)

theorem multivariate_property_of_prime_matrix_conditions (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_11929 : gamma_zero_prime_power_coset_permutation)
    (h_loc_9444 : prime_dvd_level_of_coeff_recurrence) (h_arg_2313 : level_slash_stabilizer_condition) (h_loc_8230 : sharp_szpiro_conjecture_4)
    (h_mem_2554 : weierstrass_analytic_condition) (h_arg_1422 : weierstrass_analytic_condition_2) (h_arg_1165 : two_cubic_hypothesis)
    (h_arg_8787 : weierstrass_analytic_compatibility) (h_arg_12815 : curve_lseries_compatibility) : weierstrass_polynomial_identity_7 := fun h_loc_13937 hMod =>
  weierstrass_matrix_identity h_loc_8230 h_mem_2554 curve_multivariate_property h_arg_1422
    (curve_property_of_slash_stabilizer h_arg_5855 h_arg_11929 h_loc_9444 h_arg_2313) h_arg_1165 (h_arg_12815 h_loc_13937).2.2.2
    (h_arg_8787 h_loc_13937) (h_arg_12815 h_loc_13937).1 hMod

end Corollaries_1
