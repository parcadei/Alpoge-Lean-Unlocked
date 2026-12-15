import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.ExistsLatticeReprOfMem_M83603
import P.ScaledBallMeanLeIntegral_M52004
import P.RiemannThetaAddition_M29784
import P.MemAdjointIffLatticePair_M02552
import P.SkewPairingOfTendsto_M62452
import P.ClosedProjectiveEmbedding_M06525
import P.BranchedFiberData_M63081

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
namespace SchemeDifferentials

section
open MvPolynomial MonomialExpansion

end

open AdjointGeneratingTriple

end SchemeDifferentials

open SchemeDifferentials

theorem substitution_addition_law {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : auxiliary_index_type (Fin g) → k} (h : EvenThetaCharacter r E θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : coefficient_order_condition r θ) : BihomogeneousAdditionLaw r (exists_homogeneous_polynomial_over_algebra (r ^ 2) E θ) := bihomogeneous_addition_law_substitution h hr h₀ hs

end DualLieFrames.T
