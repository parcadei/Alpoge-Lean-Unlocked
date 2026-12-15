import P.NumberFieldCoordinateConditions_M62711
import P.PrimeSpecializationOfUniformizer_M98016
set_option autoImplicit false

theorem CanonicalHeights_1.P.height_data_reindex (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) : CanonicalHeights_1.valuation_conditions_comap_iff := by
  intro ι _ k x fd m
  obtain ⟨N, a, b, c⟩ := CanonicalHeights_1.P.Pad_200.prime_specialization_of_uniformizer k (CanonicalHeights_1.tendsto_of_flat_valuation_transfer x) none rfl (fun o => o.rec k.one_mem m) CanonicalHeights_1.ht fun F _ _ => he (Option ι) F
  exact ⟨N, a, b, fun v n u i => c v n u (some i)⟩
