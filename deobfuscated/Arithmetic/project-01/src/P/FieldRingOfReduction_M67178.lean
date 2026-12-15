import P.ReductionAndAtlasHypotheses_M18148
import P.ProjectiveGeneratorsTrdegBound_M11245

set_option autoImplicit false

namespace ProjectiveVarieties_1

theorem field_ring_of_reduction : ReductionAndAtlasHypotheses → absolute_valuation_condition := fun o _ _ E _ _ _ _ _ z hn hz => by
  obtain ⟨d, q, G, hG, hS⟩ := ProjectiveDerivations.filtered_piece_le_homogeneous_image (E := E) z 0 (hz 0).1
  exact ⟨d, q, G, ProjectiveDerivations.pro_100 o.sat o.gen o.local_ratio_and_ne_zero o.smooth_hypersurface_condition_1 o.derive z hn hz G hG hS,
    fun h => (hz 0).1 (congrFun h 0), hS⟩

end ProjectiveVarieties_1
