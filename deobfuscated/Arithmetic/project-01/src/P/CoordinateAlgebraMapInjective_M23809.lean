import P.EquivariantCoordinateAlgebra_M95339

namespace int_106.Int_102

open NumberField Module IntermediateField

noncomputable def algebraic_number_action_1 (k : Equ_100) : compatible_group_actions k →* (Alg_100 ≃ₐ[ℚ] Alg_100) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coordinate_algebra_map_injective (k : Equ_100) : Function.Injective (algebraic_number_action_1 k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem restriction_range_eq_fixing_subgroup (k : Equ_100) : (algebraic_number_action_1 k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixing_subgroup_eq_map {k : Equ_100} [NumberField k] {N : Subgroup (compatible_group_actions k)} (hN : subgroup_action_condition N) :
    (fixedField (N.map (algebraic_number_action_1 k))).fixingSubgroup = N.map (algebraic_number_action_1 k) := by
  have : IsAlgClosure ℚ Alg_100 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ Alg_100 := IsAlgClosure.isGalois ℚ Alg_100
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set Alg_100)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set Alg_100)).fixingSubgroup ≤ N.map (algebraic_number_action_1 k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (algebraic_number_action_1 k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end int_106.Int_102
