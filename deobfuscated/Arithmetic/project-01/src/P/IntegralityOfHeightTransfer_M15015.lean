import P.InseparableResidueComparison_M45289
import P.AevalPreservesCongruence_M40069

set_option autoImplicit false
noncomputable section

namespace ProjectiveVarieties_1.E

theorem integrality_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → derivation_det_mul_integral_mem_adjoin := by
  intro _ _ N c k L _ _ _ _ ξ κ G σ ht hG hi h2 hw
  exact complex_binary_matrix.prime_specialization_of_uniformizer ξ κ G σ _ ht hG hi (Set.image_eq_range ξ _) h2 hw

end ProjectiveVarieties_1.E
