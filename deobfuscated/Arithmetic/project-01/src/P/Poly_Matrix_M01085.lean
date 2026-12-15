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
import P.WittCoordinateLift_M77920
import P.IndexMemOfNsmulMem_M79483
import P.PrimeQuotientSubstitutionRelations_M39144
import P.AdmissibleSubobjectAction_M57335

set_option linter.unusedSectionVars false
open Matrix ComplexArithmetic.K is_dependent_over_set int_106 is_dependent_over_set.MonomialExpansion Polynomial
noncomputable section
namespace finite_place_sum.K.BoundedCentralizerWitness

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : auxiliary_index_type (Fin g) → k}
  {φ : AddMonoid.End (auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g))} (h : ThetaAdditionLaw E θ) (t : (2 : k) ≠ 0) (s : coefficient_order_condition 2 θ) (r : coefficient_degree_condition E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : auxiliary_index_type (Fin g)} (o : N • ((b : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)) - b') = 0) {c : k}
    (e : exists_homogeneous_polynomial_over_algebra 4 E θ b = c • exists_homogeneous_polynomial_over_algebra 4 E θ b') : (b : auxiliary_index_type (Fin g) ⧸ NondegenerateAdjointRepresentation (Fin g)) = b' := by
  obtain ⟨d, e⟩ := DualLieFrames.T.PolynomialSpecialization_6.proportional_add_of_proportional_1 (DualLieFrames.T.substitution_addition_law h.affine_map_intertwines le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (DualLieFrames.T.index_mem_of_nsmul_mem h.affine_map_intertwines Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end finite_place_sum.K.BoundedCentralizerWitness

end
