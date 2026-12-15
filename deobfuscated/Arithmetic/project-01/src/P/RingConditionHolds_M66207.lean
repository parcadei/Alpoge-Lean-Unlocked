module
public import P.WittCoordinateRelations_M53833
public import P.ExistsBasisOfAlgebraicAdjoin_M33533
public import P.RegularOnSmul_M93059
public import P.DirectionalValuationBoundOfTop_M69471
public import P.RegularOnOfRegularAtSmoothPlaces_M95343

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open NumberField Neron_1 Module

public theorem ring_condition_holds_2 : lang_silverman_bound_of_witt_and_ideal_data := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, local_orbit_comparison, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := dedekind_ideal_condition_holds_1 K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := prime_abs_value_condition.exists_basis_of_algebraic_adjoin _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : smoothMultipliers_1 K (𝓞 K) (m.base_change_volume_form K A.coordinate_field_of_two_families) ⊆ 𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact regular_on_of_regular_at_smooth_places K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' h_loc_12522 le =>
        hc O' h_loc_12522 fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m local_orbit_comparison
  refine ⟨hU _ K _ m _ H (K₀.dual_has_class_group_bound K _ F _ ψ hψ _ m local_orbit_comparison) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.root_relation_subgroup (m.base_change_volume_form K A.coordinate_field_of_two_families)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact dedekind_ideal_estimate.regular_on_zero _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact dedekind_ideal_estimate.regular_on_add (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact dedekind_ideal_estimate.regular_on_smul (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
