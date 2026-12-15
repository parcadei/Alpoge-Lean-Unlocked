import P.InseparableResidueComparison_M45289
import P.ContDiffAtSmulFderivApply_M22449
set_option autoImplicit false

namespace ProjectiveVarieties_1.E
theorem ideal_condition_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → homogeneous_linear_nonvanishing_condition := fun _ _ _ _ _ _ _ I a b => exists_symplectic_action_with_shift.homogeneous_ideal_dependence I a b
end ProjectiveVarieties_1.E
