module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

universe u

theorem projective_polynomial_condition_4 : projective_polynomial_property_1.{u} := by
  intro hme_109 ι B _ _ _ C d _
  have : Module.Finite B (C.local_sq_error_cutoff_estimate 0 d) := (hme_109 ι B C 0 d).2
  have : Module.FinitePresentation B (C.eventually_filtration_succ_eq d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
