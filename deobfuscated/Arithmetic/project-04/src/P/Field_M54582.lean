import P.ProjectiveSpecializationBound_M89480
import P.HypersurfaceBoundOfJacobian_M14764
set_option autoImplicit false

namespace UniformBounds_1.FieldExtension
theorem map : UniformBounds_1.embedding_control_of_finite_aut := by
  intro sub uniform_valued_extension_condition_holds uniform_valuation_bounds k K W _ _ _ _ _ _ _ f g
  have := uniform_valuation_bounds k W inferInstance g
  refine fin ((uniform_valued_extension_condition_holds k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (fg_of_adjoin_ratios_eq_top φ.equivFieldRange g.1) (hypersurface_bound_of_jacobian φ.equivFieldRange)
end UniformBounds_1.FieldExtension
