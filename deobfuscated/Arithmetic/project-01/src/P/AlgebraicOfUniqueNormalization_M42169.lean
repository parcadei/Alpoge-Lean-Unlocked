import P.NumberFieldCoordinateConditions_M69038
import P.ExistsBoundedCoeffsOfMemSpan_M09547

set_option autoImplicit false
namespace UniformBounds_1.FilteredSubspaces
theorem algebraic_of_unique_normalization : UniformBounds_1.valuation_transfer_condition_2 := by
  intro Ω R _ _ _ _ _ κ _ _ y D h M x l J w d hd d0
  exact exists_homogeneous_denominator_1 w h.tb (map_aeval_eq_zero_of_ker_le Ω x) (fun b => Submodule.subset_span ⟨J b, rfl⟩) hd d0
end UniformBounds_1.FilteredSubspaces
