import P.SmallRangeSequence_M91970
import P.ValuationBoundMappedLinearSum_M01838
set_option autoImplicit false

namespace ProjectiveVarieties_1

theorem exponential_estimate_of_smooth_hypersurface : SmoothHypersurfaceEstimates → local_growth_le_directional_bound := fun _ _ _ _ _ v _ hψ m ⟨_, _, a, e, H⟩ => LineDerivatives.line_estimate_of_local_max hψ m v a e H

end ProjectiveVarieties_1
