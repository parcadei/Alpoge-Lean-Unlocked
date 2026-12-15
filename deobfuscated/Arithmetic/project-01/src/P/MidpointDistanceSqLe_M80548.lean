import P.ExistsSubstHomPreservingConstant_M19671
import P.HasDerivAtChartAffineLine_M38166
set_option autoImplicit false

namespace UniformPoints_1.IntegralElement
theorem midpoint_distance_sq_le : UniformPoints_1.valued_field_transfer_condition := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, eventually_one_le_weighted_norm_sq, α, v, w, s, q, wed_100, hw, hs⟩ := has_100 hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, eventually_one_le_weighted_norm_sq, α, v, w, wed_100, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end UniformPoints_1.IntegralElement
