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
import P.FieldRangeLeOfRatiosGenerate_M71913

namespace DualLieFrames.T

open Complex Matrix ComplexArithmetic.K

abbrev paired_coordinate_map_2 := V (Fin 2)

abbrev lie_word_functionals := Matrix (Fin 2) (Fin 2) ℂ

def sum_109 : Fin 6 → FiniteRelationWitnesses (Fin 2) 2 := ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]),
  (![0, 1], ![1, 1]), (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

noncomputable def transfer_derivation_bounds (i : Fin 6) : paired_coordinate_map_2 := field_range_le_of_ratios_generate (sum_109 i)

noncomputable def sq_le_sum_norm_pow_sq (Ω : lie_word_functionals) (i : Fin 6) (a : paired_coordinate_map_2) : ℂ := EvenAutomorphicFunctionConditions Ω (a + transfer_derivation_bounds i) * EvenAutomorphicFunctionConditions Ω (a - transfer_derivation_bounds i)

end DualLieFrames.T
