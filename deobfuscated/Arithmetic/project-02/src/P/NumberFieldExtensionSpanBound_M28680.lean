module
public import P.ExistsFiniteExtensionContainingCoordin_M19263
public import P.PlaneCurveAtInfinity_M21385

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

theorem number_field_extension_span_bound : intermediate_field_span_condition := by
  intro hD h_loc_21030
  refine finite_index_polynomial_reduction_holds _ ?_ h_loc_21030
  intro k _ _ r ι ρ hρ ω G hS h_le_1259 hΛ E K _ _ _ _ _ _ _ o ξ hIn hadj Γ hΓ h_loc_17519
  haveI : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  obtain ⟨F, hF, h_mem_2345⟩ := exists_finite_extension_containing_coordinates k r ι ρ hρ ω G E Γ hΓ
  refine hD k r ι ρ hρ ω G hS h_le_1259 hΛ E K o ξ hIn hadj F hF fun q hq => ?_
  obtain ⟨γ, hγ, x, hx, hxq, hx'⟩ := h_loc_17519 q hq
  have hxo : x o = 1 := by
    have := hx' (X o - 1) (by simp [hIn.2.1])
    simpa [sub_eq_zero] using this
  exact ⟨x, h_mem_2345 γ hγ x o hx hxo, hxq, hx'⟩

end Corollaries_1.LogCotangent_1
