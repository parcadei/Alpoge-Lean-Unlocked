import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.AddHomExactSequenceBound_M74996
import P.IdealSetUnitSubgroup_M98714
import P.GaloisMapsIdealSet_M57215
import P.UnitIndexPowerEq_M45348
import P.PolynomialCriterionOfLevelBounds_M08022

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem cyclic_unit_action_invariants (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    endomorphism_level_condition (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)) (Module.finrank K M) ∧
      endomorphism_coefficient (restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / ideal_index_1 K M p : ℕ) : ℚ) * 2 ^ (real_places_1 K M).card /
          Module.finrank K M := by
  classical
  have h_loc_5199 : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := galois_units_le_ideal_units (K := K) (M := M) S
  set σA := restrict_additive_end (galois_units_hom K M σ) (galois_unit_subgroup M) (galois_units_stable σ) with h_loc_12459
  set h_loc_21290 := restrict_additive_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_maps_ideal_set S σ) with h_ne_zero_707
  set h_loc_16842 := induced_additive_quotient_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_unit_subgroup M) (galois_maps_ideal_set S σ)
    (galois_units_stable σ) with h_loc_25095
  let f : Additive (galois_unit_subgroup M) →+ Additive (ideal_set_unit_subgroup K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (ideal_set_unit_subgroup K M S) →+
      Additive (ideal_set_unit_subgroup K M S ⧸ (galois_unit_subgroup M).subgroupOf (ideal_set_unit_subgroup K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = h_loc_21290 (f a) := fun a => rfl
  have h_loc_12568 : ∀ b, g (h_loc_21290 b) = h_loc_16842 (g b) := fun b => rfl
  have h_loc_11490 : ∀ (k : ℕ) (b : Additive (ideal_set_unit_subgroup K M S)),
      ((Additive.toMul ((⇑h_loc_21290)^[k] b) : ideal_set_unit_subgroup K M S) : Mˣ) =
        galois_units_hom K M (σ ^ k) (Additive.toMul b : ideal_set_unit_subgroup K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change galois_units_hom K M σ ((Additive.toMul ((⇑h_loc_21290)^[k] b) : ideal_set_unit_subgroup K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : h_loc_21290 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑h_loc_21290)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [h_loc_11490, h_loc_5199]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (h_loc_21290 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : h_loc_16842 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑h_loc_16842)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) h_loc_12568 (Module.finrank K M)) b]
    change g ((h_loc_21290 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨h_finite_2, h_le_5948⟩ := unit_index_power_eq σ hσ
  obtain ⟨hCf, h_le_745⟩ := quotient_unit_endomorphism_invariants σ hσ S hS
  obtain ⟨hBf, h_loc_10351⟩ :=
    (add_hom_exact_sequence_bound σA h_loc_21290 h_loc_16842 (Module.finrank K M) f g hf hg hfg hfσ h_loc_12568 hA hB hC).1 h_finite_2 hCf
  refine ⟨hBf, h_loc_10351.trans ?_⟩
  rw [show endomorphism_coefficient σA (Module.finrank K M) = _ from h_le_5948,
    show endomorphism_coefficient h_loc_16842 (Module.finrank K M) = _ from h_le_745]
  ring

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
