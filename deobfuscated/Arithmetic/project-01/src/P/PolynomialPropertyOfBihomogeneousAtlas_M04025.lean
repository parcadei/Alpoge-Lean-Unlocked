import P.BihomogeneousAtlasHypotheses_M32477
import P.InseparableResidueComparison_M82944

namespace ProjectiveVarieties_1.D

theorem polynomial_property_of_bihomogeneous_atlas : BihomogeneousAtlasHypotheses → eq_zero_of_vanishes_on_rational_blocks := fun _ _ _ P h =>
  finite_place_chordal_distance_properties.exists_rescaled_parameter_bounds (Subring.closure {(2 : ℚ)⁻¹}) (Subring.subset_closure (Set.mem_singleton _)) P fun _ _ a b => h _ ⟨a, b⟩

end ProjectiveVarieties_1.D
