import Mathlib
import P.DisjointAverageNormDistBounds_M52385
import P.CoefficientNormEstimate_M19542
import P.PeriodCoordinateListHolds_M61749
import P.PolynomialContinuity_M27385
import P.LiftingWeightLeRelativeWeight_M99660
import P.MatrixConjugateSmul_M36174
import P.DerivationMulPeriodMatrixEqZero_M85179
import P.OfRealMatrixMul_M21111
import P.RecoverCoordinatesByEvaluation_M77679
set_option autoImplicit false

namespace SiegelGeometry

theorem padic_lie_comparison : PadicLieComparison := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨FiniteMatrix_4.place_specialization_siegel_transition h hs, FiniteMatrix_4.siegel_transition_mem h s⟩,
    fun Y hY hS => FiniteMatrix_4.exists_unique_symmetric_transition h hY hS, fun s hs => ⟨ComplexMatrixAlgebra.siegel_transition_identity h hs,
      ComplexSiegelMatrices.pos_def_transition_complement h hs⟩, fun 𝔩 h_arg_3462 => MatrixKernel_1.slice_membership_iff 𝔩 h_arg_3462 ?_⟩
  intro Y hY hS
  exact (FiniteMatrix_4.exists_unique_symmetric_transition h hY hS).exists

end SiegelGeometry
