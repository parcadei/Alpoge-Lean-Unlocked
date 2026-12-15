import P.InseparableResidueComparison_M45289
import P.ExistsBoundedLocalIdealExpansion_M86738
set_option autoImplicit false

namespace ProjectiveVarieties_1.E

theorem finite_ball_data_of_height_transfer : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → FiniteSetWithZeroAndFinset := fun _ _ _ _ _ _ _ _ hd h =>
  ⟨binary_cubic_covariant.exists_bounded_local_ideal_expansion hd (binary_cubic_covariant.le h), fun β => binary_cubic_covariant.pow_mul_mem_of_span_mul_le hd h β fun z => Submodule.subset_span ⟨z, rfl⟩⟩

end ProjectiveVarieties_1.E
