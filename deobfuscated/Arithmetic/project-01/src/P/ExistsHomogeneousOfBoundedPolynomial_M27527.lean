import P.OrthogonalTripotentDecomposition_M32657
import P.AdjointSubEqSmulImaginaryUnit_M99945
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData

theorem exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1 := by
  intro k K _ _ _ _ fg σ _ _ z tb
  obtain ⟨D, du⟩ := exists_dual_derivations_of_transcendence_basis tb
  exact ⟨⟨D, ⟨fg, tb, du⟩, fun D' h => funext fun a => exists_compatible_dual_derivation tb fun b => (h.dual a b).trans (du a b).symm⟩,
    fun z' E h => ⟨derivation_criterion_of_generators tb h.dual, fun D' h' u => jacobian_chain_rule tb h'.dual E u⟩⟩

end UniformBounds_1.ValuationMatrixData
