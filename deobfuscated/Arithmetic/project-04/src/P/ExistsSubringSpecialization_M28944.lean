import P.HomCongruenceOfTraceNondegenerate_M03969
import P.UniformPointCondition_M44144

namespace w_arith.ProjectiveHeights_1

theorem szpiro_and_geometric_reduction_and_finiteness : Birational_1 fun n => ack 9 (n + 1) := fun n => UniformPoints_1.Top.sharp_mordell_all_nested_bound_iff_growth n _ le_rfl

theorem projective_valuation_criterion : projective_valuation_matrix_condition := (arithmetic_growth_of_auxiliary_bounds szpiro_and_geometric_reduction_and_finiteness).1.1

theorem exi_118 : dyadic_derivation_condition := (arithmetic_growth_of_auxiliary_bounds szpiro_and_geometric_reduction_and_finiteness).1.2.1

theorem hyperbolic_of_observable_filtration : Hyperbolic_1 := (arithmetic_growth_of_auxiliary_bounds szpiro_and_geometric_reduction_and_finiteness).1.2.2.1

theorem rational_functions_take_values_comp_spec : marked_label_condition := (arithmetic_growth_of_auxiliary_bounds szpiro_and_geometric_reduction_and_finiteness).1.2.2.2

end w_arith.ProjectiveHeights_1
