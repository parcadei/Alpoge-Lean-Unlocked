import P.ReductionAndAtlasHypotheses_M18148
import P.FieldRangeLeOfRatiosGenerate_M37675

namespace ProjectiveVarieties_1

theorem presentation_parameters_of_fixed_degree : ReductionAndAtlasHypotheses → presentation_parameter_condition := fun _ _ w r Δ => AnalyticNeighborhood_3.analytic_at_orbit_coordinates Metric.isOpen_ball (convex_ball w r) Δ

end ProjectiveVarieties_1
