import P.GaloisEquivariantPlaneData_M89221
import P.ExistsColumnChoiceForDetProduct_M97446

set_option autoImplicit false
namespace SmoothHypersurfaces_1

theorem field_group_condition : analytic_charts_and_fiber_transitivity := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => indexed_polynomial_parameter_condition.exists_column_choice_for_det_product h.transcendental_1 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => indexed_polynomial_parameter_condition.trans h.fixed φ ψ e⟩

end SmoothHypersurfaces_1
