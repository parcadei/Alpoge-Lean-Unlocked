module
public import P.ThetaCoordinatePair_M33885

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

private theorem is_fraction_ring_of_adjoin_eq_top {L K : Type} [Field L] [Field K]
    [Algebra L K] (T : Set K) (hT : IntermediateField.adjoin L T = ⊤) :
    IsFractionRing (Algebra.adjoin L T) K :=
  IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin L T := hT ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩

theorem intermediate_field_finset_property : algebraic_extension_condition := by
  intro L K _ _ _ g S hS x f hx hf
  let T : Set K := (S : Set K) ∪ Set.range x ∪ {f}
  have hT : IntermediateField.adjoin L T = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact IntermediateField.adjoin.mono _ _ _ (Set.subset_union_left.trans Set.subset_union_left)
  have hfin : T.Finite :=
    (S.finite_toSet.union (Set.finite_range x)).union (Set.finite_singleton f)
  have h_loc_6446 : ∀ j, x j ∈ Algebra.adjoin L T := fun j =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have h_loc_21738 : f ∈ Algebra.adjoin L T := Algebra.subset_adjoin (Or.inr rfl)
  exact ⟨{ ring := Algebra.adjoin L T
           algebra_map_compatibility := Subalgebra.fg_def.2 ⟨T, hfin, rfl⟩
           isFractionRing := is_fraction_ring_of_adjoin_eq_top T hT
           coord := fun j => ⟨x j, h_loc_6446 j⟩
           isTranscendenceBasis := hx
           coeff := ⟨f, h_loc_21738⟩
           coeff_ne_zero := fun h => hf (congrArg Subtype.val h) }, fun _ => rfl, rfl⟩

end w_arith.AbelianHeights_1
