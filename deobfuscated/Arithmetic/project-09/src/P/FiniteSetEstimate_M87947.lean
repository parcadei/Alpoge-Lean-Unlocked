import P.PrimeResidueOfResidueMeasure_M44110

namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_of_composition
open w_arith.E w_arith.E.SubmoduleLimitModel

theorem finite_set_estimate_3 : prime_divisibility_condition := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP h_loc_24806 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at h_loc_24806
    obtain ⟨hs, hc⟩ := hM P hP h_loc_24806.2
    exact hT P hP h_loc_24806.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.backward_orbit_bound_of_composition
