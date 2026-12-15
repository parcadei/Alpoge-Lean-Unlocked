module
public import P.MapAevalInt_M26368

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1

open number_field_valuation_bound_8 in
theorem number_field_valuation_bound_39 : number_field_valuation_bound_8 := by
  intro G G' G'' blo_104 hJ' hT h_loc_23519 h_le_6322 submodule_integrality hFE h_loc_6413 h_loc_9608 h_loc_15266 h_loc_14443 h_le_13 g k _ _ θ r ι ι' _ ρ hρ ω G₀ commuting_matrix_polynomial_relation nonvanishing_on_closed_ball_of_frequently hΛ hsize
    h_loc_11455 K _ _ o ζ hgen σ hσ h_ne_zero_788 F E _ _ _ _ _ _ _ _ P n z h_loc_9292 hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact exists_metric_segment_extension blo_104 hJ' hT h_loc_23519 h_le_6322 submodule_integrality hFE h_loc_6413 h_loc_9608 h_loc_15266 h_loc_14443 h_le_13 ⟨k, r, ι, ρ, hρ, ω, G₀, commuting_matrix_polynomial_relation, nonvanishing_on_closed_ball_of_frequently, E⟩
    ⟨inferInstance, hsize, h_loc_11455⟩ hΛ K o ζ hgen hσ h_ne_zero_788 F P n z h_loc_9292 hn hz

end Corollaries_1.LogCotangent_1
