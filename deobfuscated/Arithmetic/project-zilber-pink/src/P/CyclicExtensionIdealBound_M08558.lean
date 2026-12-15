import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.CyclicUnitActionInvariants_M28329
import P.ProdGaloisPowersEqNorm_M62106
import P.ProdGaloisPowersEqNorm_M57210

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem cyclic_extension_ideal_bound (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : ideal_family_condition K (· ∈ S))
    (h_loc_2301 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (congruence_units K M S k).relIndex (s_unit_subgroup K S) ≤
      (∏ p ∈ S, Module.finrank K M / ideal_index_1 K M p) * 2 ^ (real_places_1 K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := ScaleSeparationBounds.cyclic_unit_action_invariants σ hσ S hS
  have h2 := ScaleSeparationBounds.card_fixed_points_cyclic_units σ hσ S hS hK h_loc_2301
  have h3 := ScaleSeparationBounds.cyclic_unit_lattice_bound σ hσ S hS k hfin.1
  unfold FiniteGroupCounting_1.endomorphism_coefficient at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (FiniteGroupCounting_1.integral_differential_tensor_lattice (ScaleSeparationBounds.restrict_additive_end (ScaleSeparationBounds.galois_units_hom K M σ)
      (ScaleSeparationBounds.ideal_set_unit_subgroup K M S) (ScaleSeparationBounds.galois_maps_ideal_set S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / ideal_index_1 K M p) * 2 ^ (real_places_1 K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (FiniteGroupCounting_1.integral_differential_tensor_lattice (ScaleSeparationBounds.restrict_additive_end (ScaleSeparationBounds.galois_units_hom K M σ)
      (ScaleSeparationBounds.ideal_set_unit_subgroup K M S) (ScaleSeparationBounds.galois_maps_ideal_set S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / ideal_index_1 K M p : ℕ) : ℚ) * 2 ^ (real_places_1 K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
