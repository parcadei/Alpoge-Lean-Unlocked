import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 IntermediateField

namespace FiniteSubfieldData

theorem exists_generating_finset_containing (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [IsCurveFunctionField k₀ F₀] : ∃ z : Finset F₀, adjoin k₀ (z : Set F₀) = ⊤ := by
  classical
  obtain ⟨x, -, hfin⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k₀) (F := F₀)
  have : IsNoetherian (adjoin k₀ {x}) F₀ := IsNoetherian.iff_fg.mpr hfin
  obtain ⟨t, ht⟩ := (⊤ : IntermediateField (adjoin k₀ {x}) F₀).fg_of_noetherian
  refine ⟨insert x t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, ht, restrictScalars_top]

theorem algebra_map_mem_adjoin {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) {z : Set F₀}
    (hz : adjoin k₀ z = ⊤) (y : F₀) : Φ y ∈ adjoin k (Φ '' z) := by
  have hy : y ∈ adjoin k₀ z := hz ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ (Set.mem_image_of_mem _ hx)
  | algebraMap x => rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem adjoin_image_of_compatible_maps {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) (z : Finset F₀)
    (hz : adjoin k (Φ '' (z : Set F₀)) = ⊤) :
    TwoPointTestFunction (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => φ) fun _ => Φ where
  const := EventuallyFieldHom.eventually_field_hom_of_ring_hom _ fun _ => φ
  hom := EventuallyFieldHom.eventually_field_hom_of_ring_hom _ fun _ => Φ
  comm c := .of_forall fun _ => hc c
  gen := ⟨z, .of_forall fun _ => hz⟩

end FiniteSubfieldData

theorem valuation_subfield_bound : intermediate_field_condition_12 := by
  intro hL k₀ F₀ _ _ _ _
  obtain ⟨z, hz⟩ := FiniteSubfieldData.exists_generating_finset_containing k₀ F₀
  refine ⟨fun k _ _ i => ?_, fun i j hj => ?_⟩
  · let _ : Algebra k₀ k := i.toAlgebra
    obtain ⟨F, _, _, _, _, _, _, hF, htop, -⟩ := hL.extension_condition_5 k₀ F₀ k
    have hc : ∀ c, algebraMap F₀ F (algebraMap k₀ F₀ c) = algebraMap k F (i c) := fun c => by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k₀ k F]
      rfl
    refine ⟨F, _, _, hF, algebraMap F₀ F, FiniteSubfieldData.adjoin_image_of_compatible_maps i _ hc z ?_⟩
    rw [eq_top_iff, ← htop, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact FiniteSubfieldData.algebra_map_mem_adjoin i _ hc hz y
  · refine FiniteSubfieldData.adjoin_image_of_compatible_maps i j.toRingHom hj z ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := j.surjective y
    exact FiniteSubfieldData.algebra_map_mem_adjoin i j.toRingHom hj hz x

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
