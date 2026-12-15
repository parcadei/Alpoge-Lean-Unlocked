import P.ArithmeticAction_M05916
import P.ExistsDualCoordinateExpansion_M44344

theorem SmoothHypersurfaces_1.hypersurface_valuation_comparison : SmoothHypersurfaces_1.valuation_comparison_condition_8 := fun _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨fun a D h => SmoothHypersurfaces_1.derivative_independence.exists_computable_phase_bound D h a, SmoothHypersurfaces_1.derivative_independence.hypersurface_bound_of_jacobian⟩, fun _ _ => SmoothHypersurfaces_1.derivative_independence.exists_dual_coordinate_expansion, fun _ _ _ _ _ => ⟨SmoothHypersurfaces_1.derivative_independence.up, fun _ _ _ => SmoothHypersurfaces_1.derivative_independence.pol_100⟩⟩
