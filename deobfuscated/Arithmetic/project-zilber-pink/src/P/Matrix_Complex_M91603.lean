import P.FgAdjoinAndIsTranscendenceBasis_M74933
import P.CoordinateLiftMulVec_M05025
import P.AnalyticInjectiveDerivativeEstimate_M34267

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
end is_admissible_matrix
