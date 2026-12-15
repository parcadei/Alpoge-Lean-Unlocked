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
import P.ExistsBoundedCounterexampleCondition_M53868

set_option linter.unusedSectionVars false
open Matrix ComplexArithmetic.K is_dependent_over_set int_106 is_dependent_over_set.MonomialExpansion Polynomial
noncomputable section
namespace finite_place_sum.K.BoundedCentralizerWitness

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : auxiliary_index_type n → k}
  {u u' φ : AddMonoid.End (auxiliary_index_type n ⧸ NondegenerateAdjointRepresentation n)} {m m' q : ℕ}
variable (h : ThetaAdditionLaw E θ) (t : (2 : k) ≠ 0) (s : coefficient_order_condition 2 θ)
include h
include s

theorem exists_nonzero_homogeneous_substitution (a : auxiliary_index_type n) : ∃ i, exists_homogeneous_polynomial_over_algebra 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := theta_character_translation E (quadruple_mem_of_double_mem m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.affine_map_intertwines (4 • a)).symm.trans_ne (mul_ne_zero (affine_derivative_ne_zero h.affine_map_intertwines _) o))⟩

include t
end finite_place_sum.K.BoundedCentralizerWitness

end
