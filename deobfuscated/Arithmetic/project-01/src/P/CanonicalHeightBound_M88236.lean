import P.NumberFieldCoordinateConditions_M62711
import P.ExistsUniformValuationBoundOfIsAlgebra_M65822
set_option autoImplicit false

open CanonicalHeights_1.P.NaturalArithmetic_2 in
theorem CanonicalHeights_1.P.canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound := by
  unfold CanonicalHeights_1.uniform_height_difference_bound CanonicalHeights_1.exists_ring_maps_with_nilpotent_images
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => factorial_mem_prime_of_log_norm_bound h (by omega), fun _ _ _ => power_series_map_of_derivations _ _ (by omega),
    fun _ a _ p => exists_auxiliary_scale (by omega) p, fun j R a b => ⟨prime_power_modulus_comparison j R, log_height_ratio_le (by omega) a b⟩⟩
