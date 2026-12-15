module
public import P.ThetaTermTranslate_M04422
public import P.PeriodLatticeCountable_M24100
public import P.AnalyticExpansionMul_M31813
public import P.Count_M59769
public import P.WittFiltrationFinsetProd_M50768
public import P.AnalyticDifferentialCondition_M07509
public import P.PrimeResidueRationalBound_M60916
public import P.AnalyticExpansionMul_M76342
public import P.WeightedNormMulLe_M63932
public import P.FiniteFamilyAnalyticCondition_M10898
public import P.ExistsRealInvertibleIntertwiner_M11531
public import P.RelativeIdealTransformMonotone_M95680
public import P.SubmoduleLiftOfUnit_M92605

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1

theorem polynomial_elimination_criterion_1 : reduction_elimination_condition :=
  polynomial_elimination_of_matrix_cut
    { order := power_series_derivative_rule
      point_subgroup := analytic_extension_condition_34
      count := analytic_ideal_condition
      exists_nonsingular_derivative_matrix := power_series_inverse
      analytic_continuation_2 := shifted_series_unit_identity_holds
      theta := analytic_differential_condition_61
      zeros := finite_family_analytic_condition
      exists_bihomogeneous_coordinates := open_section_evaluation_holds
      translation := analytic_polynomial_reduction_holds_1
      dedekind_extension_condition_holds_10 := formal_derivative_reduction_1
      place_estimate_of_extension_laws := analytic_submodule_condition
      exists_ne_zero_congruent_abs_norm_le := exists_theta_high_order_zero
      line := period_orbit_bound_holds
      distinct := prime_residue_rational_bound }

end Corollaries_1.zilber_pink_conjecture_1
