module
public import P.AlmostCollinearOrCospherical_M23286

@[expose] public section

namespace Corollaries_1.ArithmeticHeights_1

open Complex

theorem complex_finite_index_property : finite_family_condition_13 := by
  intro N B h_loc_6968 h_le_3236 S hRS hN
  obtain ⟨T, hTS, integral_base_eq, hl | ⟨c, r, hc⟩⟩ := h_loc_6968 S hRS (lt_of_le_of_lt (by norm_cast; omega) hN)
  · exact ⟨T, hTS, Or.inl ⟨hl, integral_base_eq⟩⟩
  have hB : (B : ℕ∞) < T.encard := by
    by_contra! h_loc_17789
    have : S.encard ≤ ((N + B + 4 : ℕ) : ℕ∞) := by
      calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
        _ ≤ 4 + B := add_le_add integral_base_eq h_loc_17789
        _ ≤ _ := by norm_cast; omega
    exact (lt_of_lt_of_le hN this).false
  let e := orthonormalBasisOneI.repr.symm
  have hR : complex_set_condition_1 (e '' S) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hRS p hp q hq
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  have hcos : EuclideanGeometry.Cospherical (e '' T) := by
    refine ⟨e c, r, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [e.dist_map]
    exact hc p hp
  obtain ⟨T', -, h_arg_3495, c', r', hc'⟩ :=
    h_le_3236 (e '' S) (e '' T) hR (Set.image_mono hTS) (e.injective.encard_image T ▸ hB) hcos
  refine ⟨S ∩ e ⁻¹' T', Set.inter_subset_left, Or.inr ⟨⟨e.symm c', r', fun p hp ↦ ?_⟩, ?_⟩⟩
  · rw [← e.dist_map, e.apply_symm_apply]
    exact hc' (e p) hp.2
  · rw [Set.sdiff_self_inter, ← e.injective.encard_image, Set.image_sdiff_preimage]
    exact h_arg_3495

end Corollaries_1.ArithmeticHeights_1
