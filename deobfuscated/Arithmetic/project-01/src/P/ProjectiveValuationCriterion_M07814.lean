import P.FiniteNumberFieldConditionOfConductor_M94002
import P.LogBoundOfPrimitiveCode_M97356
import P.IdealConditionOfLogBound_M38467
import P.Count_M66235
import P.IdealNatBoundOfConductor_M11675
import P.ValuationConditionOfSharpConductor_M30943
import P.IntermediateFieldConditionOfValuation_M89228
import P.FiniteIdealConditionOfExtension_M92906
import P.ProjectiveValuationOfPolynomialBound_M07013
import P.Count_M69137

namespace ProjectiveVarieties_1.L

theorem polynomial_arithmetic_consequences : PolynomialArithmeticConsequences where
  computation_eq_2 := finite_number_field_condition_of_conductor
  aux_computation_eq := log_bound_of_primitive_code_1
  ideal_norm_eq := ideal_condition_of_log_bound
  norm_computation_eq := finite_ideal_condition_of_conductor
  arithmetic_computation_eq := ideal_nat_bound_of_conductor
  comparison_eq := valuation_condition_of_sharp_conductor
  final_computation_eq := intermediate_field_condition_of_valuation
  countP := finite_ideal_condition_of_extension
  projective_valuation_criterion := projective_valuation_of_polynomial_bound

end ProjectiveVarieties_1.L

theorem ProjectiveVarieties_1.ShafarevichVarieties_1.projective_valuation_criterion : ProjectiveVarieties_1.ShafarevichVarieties_1.projective_valuation_matrix_condition :=
  have o := ProjectiveVarieties_1.K.valued_polynomial_conditions
  have q := ProjectiveVarieties_1.K.valuation_chart_hypotheses
  have l := q.nonneg_real_of_valuation o
  have c := q.chartAt o l
  ProjectiveVarieties_1.L.shafarevich_of_field_bounds ProjectiveVarieties_1.K.sharp_conductor_hypotheses ProjectiveVarieties_1.K.polynomial_extension_axioms ProjectiveVarieties_1.K.weighted_gauge_construction ProjectiveVarieties_1.L.polynomial_arithmetic_consequences (ProjectiveVarieties_1.E.conductor_level_reduction.search ProjectiveVarieties_1.E.effective_level_hypotheses) ProjectiveVarieties_1.B.valuation_condition_of_geometric_reduction ProjectiveVarieties_1.K.absolute_valuation_condition_holds
    ProjectiveVarieties_1.K.dedekind_extension_condition_holds_5 ProjectiveVarieties_1.K.dedekind_place_condition_holds ProjectiveVarieties_1.F.ring_relation (q.algebra_condition_of_bounds o l c (q.finite_condition_of_valuation_1 o l c))
    (q.algebra_condition_of_valuations o l c (q.finite_condition_of_valuation_1 o l c) (q.number_field_extension_data o) (q.polynomial_valuation_condition_38 o)) (q.ideal_condition_of_bound o l) (q.pick o)
