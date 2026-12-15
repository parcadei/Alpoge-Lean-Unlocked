import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.ContDiffClmApplyOfContDiff_M93975

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}

theorem index_mem_of_nsmul_mem {k : Type} [Field k] {r : ℕ} {E : ℚ → k} {θ : auxiliary_index_type (Fin g) → k} (h : EvenThetaCharacter r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : coefficient_order_condition r θ) (he : coefficient_degree_condition E) {a : auxiliary_index_type (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ NondegenerateAdjointRepresentation _) {c : k}
    (hc : exists_homogeneous_polynomial_over_algebra (r ^ 2) E θ a = c • exists_homogeneous_polynomial_over_algebra (r ^ 2) E θ 0) : a ∈ NondegenerateAdjointRepresentation _ :=
  PolynomialSpecialization_6.inj h hr h₀ hs he hm ha hc

end DualLieFrames.T
