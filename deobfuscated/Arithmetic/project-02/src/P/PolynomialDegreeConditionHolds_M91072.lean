import P.ExistsValuationExtensionAdjoin_M57166
import P.ContainsSpecialLinear_M16252
namespace w_arith.EffectiveForm_1
open SubfieldCoordinates

theorem polynomial_degree_condition_holds_2 : polynomial_degree_condition_146 := fun growth_duality_hypotheses_of_size_bounds =>
  { embed := exists_complex_same_power_classes
    shadow := siegel_scale_of_same_power_classes
    witness := exists_algebraic_solution_over_coordinates
    free := same_power_classes_prepend
    relation := exists_vanishing_and_nonvanishing_parameter growth_duality_hypotheses_of_size_bounds.code
    avoid := exists_transcendental_outside_countable }

end w_arith.EffectiveForm_1
