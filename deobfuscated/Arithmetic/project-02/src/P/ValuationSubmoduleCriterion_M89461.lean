import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

namespace w_arith.IntermediateFieldIndependence_2

open Module

theorem valuation_submodule_criterion : common_valuation_lifting_condition := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, commuting_matrix_polynomial_relation⟩ := adapted_coordinates_span W
  have h_loc_16993 : is_bounded_subspace ν (Submodule.span Ω (Set.range (exists_valuation_adapted_coordinates W))) := by rw [commuting_matrix_polynomial_relation]; exact hν
  have h_loc_24349 : is_bounded_subspace ν' (Submodule.span Ω (Set.range (exists_valuation_adapted_coordinates W))) := by rw [commuting_matrix_polynomial_relation]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (exists_valuation_adapted_coordinates W) h_loc_16993 hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (exists_valuation_adapted_coordinates W) h_loc_24349 hi
  have hML := hM L Ω t hb
  refine ⟨Isn_100.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold weighted_subspace_height
  rw [← hML.valuation_extension_condition_77.fg_adjoin_and_is_transcendence_basis hML.both h1.1 h2.1]
  rfl

end w_arith.IntermediateFieldIndependence_2
