import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144
import P.ExistsNonzeroGenericPoint_M37638

namespace finite_place_sum.ThetaLevelHypotheses

open int_106 PairedCoreHypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : Equ_100} {A : Abe_100 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits EffectiveFaltings_1 GeometricLimits TensorProduct AnalyticGeometry
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_finite_pointwise_stabilizer_witness (P : PairedCoreHypotheses.TranslatedThresholdFamily A) : ∃ S : Finset Alg_100, ∀ g : compatible_group_actions K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact exists_nonzero_generic_point P

end finite_place_sum.ThetaLevelHypotheses
