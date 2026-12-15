import P.RadicalMapMaximalIdealOfReducedFibers_M20961

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

def infinite_place_coordinate_bound_1 : Prop := siegel_generator_iteration_bounds → transfer_condition_2

def infinite_place_coordinate_hypothesis : Prop := siegel_generator_iteration_bounds → uniform_real_growth_condition

def core_conclusion : Prop := siegel_generator_iteration_bounds → has_nonsingular_point

end w_arith.FixedDegree_1
