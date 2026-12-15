import P.MultivariatePolynomialCriterionHolds_M46060
import P.PolynomialSizeNonneg_M85779
import P.HouseDetLe_M90761
import P.CoeffTransformEqDerivative_M89004
import P.BaseChangeOfCompatibleMaps_M10989
import P.AbcHeightNonneg_M10147
import P.MapBinarySpecialization_M22706
import P.CombinedPolynomialBoundDominates_M09949
import P.CoeffDegreeLeWeightedDegree_M67484

namespace w_arith.D

theorem combined_degree_estimate_1 {cm cartier_operator_of_perfect_field cg ci : ℕ → ℕ → ℕ → ℕ} (hm : multiplicity_bound_condition cm) (hq : perfect_field_bound_condition cartier_operator_of_perfect_field)
    (hg : rank_le_specialized_rank_away_from_exception → bivariate_resultant_map → ternary_growth_condition auxiliary_degree_bound_2 → generator_bound_condition cg) (hi : interpolation_bound_condition ci) :
    uniform_triple_bound_condition (combined_polynomial_bound_1 (combine_ternary_degree_bounds cm cartier_operator_of_perfect_field) (combined_degree_bound_3 cg ci) (ternary_function_degree_bound auxiliary_degree_bound_2)) :=
  house_bound_of_matrix_condition (hm := hm) (hq := hq) (hr := multivariate_polynomial_criterion_holds) (hs := auxiliary_degree_estimate_2)
    (h_loc_21736 := fun hm hq => integral_house_bound_of_degree hm hq) (h2 := arithmetic_polynomial_condition_holds_14) (hk := field_independence_property)
    (hg := hg) (hw := curve_field_criterion_holds) (hi := fun _ _ _ _ _ => hi)
    (h_loc_24669 := fun hg hi => combined_degree_bound_valid hg hi) (h4 := polynomial_bound_of_fiber_reduction _ _ _)
    (h_le_825 := fun hr hs => recursive_degree_bound_suffices hr hs)

end w_arith.D
