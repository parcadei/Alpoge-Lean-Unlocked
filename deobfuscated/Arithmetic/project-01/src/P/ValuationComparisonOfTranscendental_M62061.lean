import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import Mathlib

set_option linter.unusedSectionVars false
namespace int_106

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace coefficients_in_subfield

omit [IsUltrametricDist Ω] in
theorem valuation_comparison_of_transcendental {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end coefficients_in_subfield

open coefficients_in_subfield
end int_106
