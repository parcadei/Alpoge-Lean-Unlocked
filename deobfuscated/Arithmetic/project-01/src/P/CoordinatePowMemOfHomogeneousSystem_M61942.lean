import P.DistLeOfRareResidueError_M82773
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 Pointwise Classical
noncomputable section
variable {κ Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ]


def finset_condition_5 (a : Finset Φ) : Prop := ∃ x ∈ a, x ≠ 0
def generated_set (a : Finset Φ) : Set Φ := exists_intermediate_field_with_indep_generators fun x : a => (x : Φ)
def coordinate_pow_mem_of_homogeneous_system (v : Place_1 κ Φ) (a : Finset Φ) : ℤ := WithZero.log (a.sup v.val)
def place_comparison_finset (v : Place_1 κ Φ) (a : Finset Φ) : Finset (BasedComparisonFamily v) := a.image fun x => dist_le_of_rare_residue_error v (x * v.eventually_norm_sub_fderiv_le_second_variable ^ coordinate_pow_mem_of_homogeneous_system v a)

end
end ValuedFieldExtensions_6
