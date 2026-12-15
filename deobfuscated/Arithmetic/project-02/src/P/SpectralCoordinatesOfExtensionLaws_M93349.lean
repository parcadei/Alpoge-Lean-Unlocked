import P.ValuativeRankOneBounds_M01964

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

theorem spectral_coordinates_of_extension_laws (h1 : adjoint_spectral_of_integral_extension) (h4 : number_field_absolute_value_law) (h5 : local_norm_condition) (h7 : rank_one_absolute_value_normalization) (h_loc_9582 : global_norm_condition) (h_loc_102 : number_field_absolute_value_condition_7)
    (hlo_156 : norm_extension_condition) (p : AbsoluteValueExtensionLaws) : SpectralCoordinateHypotheses :=
  ⟨h1 p, h4, h5, h7, h_loc_9582 p, h_loc_102 p (h1 p), hlo_156 p (h_loc_9582 p) (h_loc_102 p (h1 p))⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
