import P.OrthogonalTripotentDecomposition_M32657
import P.AdjointSubEqSmulImaginaryUnit_M99945
import P.ExistsColumnChoiceForDetProduct_M48928
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

theorem exists_intermediate_field_with_indep_generators (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) : UniformBounds_1.theta_valuation_condition := by
  intro K L _ _ _ _ t tr top gt
  obtain ⟨D, du⟩ := exists_dual_derivations_of_transcendence_basis (exists_norm_bounds_of_linear_independent tr top)
  obtain ⟨m, m0, g, symmetric_shear_conjugation, h⟩ := (exi_138 K L gt.1 Unit _ D ⟨gt.1, exists_norm_bounds_of_linear_independent tr top, du⟩ Unit fun _ => t).1 gt
  refine rational_function_valuation_criterion tr top (D ()) ((du () ()).trans (if_pos rfl)) m0 symmetric_shear_conjugation fun O exists_monic_division_degree_bound o => ?_
  obtain ⟨u, hu, b⟩ := h O ⟨exists_monic_division_degree_bound, o⟩
  refine ⟨u (), hu (), b.trans ?_⟩
  rw [eval_complexity_bound, Matrix.det_unique]
  exact mul_le_of_le_one_left' (inv_le_one_of_one_le₀ (le_max_left _ _))

end UniformBounds_1.ValuationMatrixData
