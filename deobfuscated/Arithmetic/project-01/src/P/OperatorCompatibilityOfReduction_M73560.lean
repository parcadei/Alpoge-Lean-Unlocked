import P.ReductionAndAtlasHypotheses_M18148
import P.LieWordBoundOfInjectiveSumElim_M75064
import P.AeEvalNeZeroOfNeZero_M68679

set_option autoImplicit false

theorem ProjectiveVarieties_1.operator_compatibility_of_reduction : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.operator_compatibility := fun _ _ _ _ u Δ h => by
  simp only [ProjectiveVarieties_1.CountableMeasure.derivation_cross_mul_of_cyclic]
  exact ProjectiveVarieties_1.AnalyticLimit_2.null u Δ h
