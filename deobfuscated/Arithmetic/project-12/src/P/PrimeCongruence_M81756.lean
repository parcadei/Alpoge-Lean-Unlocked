import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_map
open w_arith.E w_arith.E.SubmoduleLimitModel

theorem prime_congruence_2 : backward_orbit_bound_map := by
  intro A d n S σ _ _ Z w y e p m f semiring_polynomial hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP h_loc_24806 E hE)

theorem core_existence : congruence_bound_condition := fun _ _ => prime_congruence_2

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_map
