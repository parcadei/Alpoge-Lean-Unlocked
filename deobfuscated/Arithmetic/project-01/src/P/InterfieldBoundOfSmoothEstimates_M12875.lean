import P.SmallRangeSequence_M91970
import P.ExistsChartForParameterFiber_M10042
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties_1

theorem interfield_bound_of_smooth_estimates : SmoothHypersurfaceEstimates → valuation_compatibility_9 := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, wei_121, wn, max_le_norm_shift_add, h⟩ := FiniteGenerators_1.exists_generators_with_coordinate_ratios x fg hx
  obtain ⟨n, τ, tb⟩ := FiniteGenerators_1.exists_integer_basis_of_coeff_bound fg
  obtain ⟨Y, H⟩ := z.scheme_criterion_1 E L ⟨M, w, wei_121, wn, max_le_norm_shift_add⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, FiniteGenerators_1.exists_chart_for_parameter_fiber Y.integral_comparison_eq Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end ProjectiveVarieties_1
