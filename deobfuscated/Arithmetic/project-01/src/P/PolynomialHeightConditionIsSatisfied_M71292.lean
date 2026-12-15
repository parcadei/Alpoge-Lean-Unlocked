import P.PolynomialHeightBound_M83515
import P.PeriodSeriesRelation_M43759

namespace w_arith.FixedDegree_1

theorem polynomial_height_condition_is_satisfied : polynomial_height_condition_14 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => fixed_degree_place_criterion.MarkedSubalgebraFamily.matrix_condition_of_empty_complement hs hx hV hX

end w_arith.FixedDegree_1
