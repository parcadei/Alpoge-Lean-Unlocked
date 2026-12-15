module
public import P.WittGrowthCondition_M00354
public import P.EventuallyTwistLt_M57505

@[expose] public section

universe u

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

theorem polynomial_bound_of_chain_preimage (h_loc_16619 : projective_polynomial_hypothesis.{u})
    (h_loc_84 : graded_component_flat_of_localizations.{u}) (exists_chain_preimage : flat_of_graded_component_flat.{u}) :
    polynomial_atlas_condition_12.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ hlo_166 h_loc_2541 hex hloc
  obtain ⟨n₀, hn₀⟩ := h_loc_16619 ι B C d₀ hex
  exact ⟨n₀, fun d hd => exists_chain_preimage ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J blo_104 => h_loc_84 ι B C 𝔞 hlo_166 h_loc_2541 hloc J blo_104 d)⟩

theorem complex_condition_above_card {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.integer_degree_condition 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra blo_104
    have := hc.card_eq J blo_104
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, alternating_face_sum, graded_boundary]

theorem polynomial_condition_of_empty_case (huni : eventual_base_change_cochain_criterion.{0})
    (h_loc_14348 : polynomial_atlas_condition_12.{0}) (hpres : polynomial_tensor_condition.{0})
    (h_loc_22401 : projective_polynomial_estimate.{0}) (hbc : polynomial_tensor_map_condition.{0})
    (h_mem_816 : polynomial_tensor_extension_condition.{0}) (hme_109 : polynomial_tensor_relation_condition.{0})
    (hempty : polynomial_tensor_criterion.{0}) : polynomial_tensor_condition_1 := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, hlo_166, h_loc_2541, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := h_loc_14348 ι B C 𝔞 0 hlo_166 h_loc_2541 (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply hme_109 ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.stable_under_base_changed_endomorphism (algebraMap B B')).signed_degree_admissible j n₁ :=
    fun j hj => h_loc_22401 ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have h_loc_16379 : (C.stable_under_base_changed_endomorphism (algebraMap B B')).integer_degree_condition 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact complex_condition_above_card _ q m hq
  exact h_mem_816 ι B' (C.stable_under_base_changed_endomorphism (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank hlo_166 (hbc ι B B' (algebraMap B B') C 𝔞 h_loc_2541) q m h_loc_16379

end w_arith.AbelianHeights_1.curve_open_pair_data
