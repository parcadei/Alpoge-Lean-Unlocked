import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_permute
open Ari_102 Ari_102.number_field_zeta_condition w_arith.E w_arith.E.SubmoduleLimitModel

theorem core_comparison_2 : residue_distance_bound_of_permutation := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h_loc_24619, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 g E hE => ?_⟩
  have int_109 : permute_configuration g⁻¹ (permute_configuration g Z) = Z := funext fun α => PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g (Z α)
  have hle_121 : modular_observable_condition ((P : ℕ) ^ n) Z (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) p := by
    have := h_loc_24619 _ (permute_configuration g Z) E p hE (fun α => (hL α).prime_power_lift_condition_reindex g) g⁻¹
    rwa [int_109] at this
  have h_loc_108 : (fun α => prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex g⁻¹ (E α))) = E := funext fun α => by
    simpa using PrimeLocalAnalysis.FiniteSetMeasure.reindex_inv_reindex_1 g⁻¹ (E α)
  have key := hw P hP (fun α => prime_power_lift_condition_reindex g⁻¹ (E α)) g hle_121.1
  rw [h_loc_108] at key
  have h_loc_10644 : A.map_105 P (g • y) = g • A.map_105 P y := DenseRationalPlaceSystem.residue_map_permute P g y
  rw [← key, h_loc_10644, dist_smul]
  exact hT P hP h_loc_24806 _ hle_121

theorem core_extension_1 : modular_compatibility_condition := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP h_loc_24806 E hE => h' P hP h_loc_24806 g E hE⟩

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_permute
