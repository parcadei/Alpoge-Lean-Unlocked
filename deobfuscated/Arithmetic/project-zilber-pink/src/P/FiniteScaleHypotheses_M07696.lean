import P.HeightComparisonOfBoxParametrization_M11610

set_option autoImplicit false
namespace CoreHypotheses_1
open is_admissible_matrix

def core_hypothesis_6 : Prop := polynomial_list_admissible box_parametrization_principle
def FiniteScaleHypotheses : Prop := small_parameter_valuation_of_germ_subgroup ∧ small_parameter_valuation_of_matrix_subgroup
theorem polynomial_reduction_of_local_bounds (s : stabilizer_index_and_conjugate_bounds) (over_comap : analytic_coordinate_field_condition) (ind : analytic_differentiability_condition_3) (siegel_polynomial_transfer : zilber_pink_height_of_box_parametrization) (siegel_derivative_transfer : subfield_descent.height_comparison_of_box_parametrization) (a : core_hypothesis_6) : FiniteScaleHypotheses :=
  have z := over_comap _ s (ind _ s a)
  ⟨siegel_polynomial_transfer z, siegel_derivative_transfer z⟩
end CoreHypotheses_1
