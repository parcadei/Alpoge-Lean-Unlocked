import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntegralFieldTower

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem algebra_map_mem_adjoin (i : k →+* k') (f : F →+* F')
    (hf : ∀ c, f (algebraMap k F c) = algebraMap k' F' (i c)) (S : Set F) {x : F}
    (hx : x ∈ adjoin k S) : f x ∈ adjoin k' (f '' S) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap c => rw [hf]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem generating_base_change_of_adjoin (i : k →+* k') (j : F →+* F')
    (comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (gen : adjoin k' (Set.range j) = ⊤) (t : F') (ht : Transcendental k' t) : GeneratingFieldBaseChange i j where
  comm := comm
  gen := gen
  free := by
    by_contra h
    have hint : ∀ y ∈ Set.range j, IsIntegral k' y := by
      rintro _ ⟨x, rfl⟩
      exact isAlgebraic_iff_isIntegral.mp (not_not.mp fun hx => h ⟨x, hx⟩)
    have : Algebra.IsAlgebraic k' (adjoin k' (Set.range j)) := isAlgebraic_adjoin hint
    have ht' : t ∈ adjoin k' (Set.range j) := gen ▸ mem_top
    exact ht (IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨t, ht'⟩ : adjoin k' (Set.range j))))

end

theorem generating_base_change_comp {k F k' F' k'' F'' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] [Field k''] [Field F''] [Algebra k'' F''] {i : k →+* k'} {j : F →+* F'}
    {i' : k' →+* k''} {j' : F' →+* F''} (h : GeneratingFieldBaseChange i j) (h' : GeneratingFieldBaseChange i' j') :
    GeneratingFieldBaseChange (i'.comp i) (j'.comp j) := by
  obtain ⟨x, hx⟩ := h'.free
  refine generating_base_change_of_adjoin _ _ (fun a => by simp only [RingHom.comp_apply, h.comm, h'.comm]) ?_ _ hx
  rw [eq_top_iff, ← h'.gen, adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ adjoin k' (Set.range j) := h.gen ▸ mem_top
  have := algebra_map_mem_adjoin i' j' h'.comm _ hy
  rw [RingHom.coe_comp, Set.range_comp]
  exact this

theorem base_change_embedding_comparison {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] {μ : Ω} :
    μ ∈ derivation_vanishes_on_generated_field Ω F ↔ ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F']
      [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), GeneratingFieldBaseChange i.toRingHom j →
        GeneratingFieldBaseChange e.toRingHom j' → i μ = e μ :=
  Iff.rfl

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.IntegralFieldTower

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open IntermediateField IntegralFieldTower

theorem polynomial_extension_condition_holds : polynomial_extension_condition_48 := by
  intro _ Ω F _ _ _ _ _ Ω' F' _ _ _ _ _ i j hij μ hμ σ
  rw [base_change_embedding_comparison] at hμ
  refine ⟨base_change_embedding_comparison.mpr fun Ω'' F'' _ _ _ _ _ i' e' j' j'' h' h'' => ?_, ?_⟩
  · exact hμ Ω'' F'' (i'.comp i) (e'.comp i) (j'.comp j) (j''.comp j)
      (generating_base_change_comp hij h') (generating_base_change_comp hij h'')
  · rintro ⟨j₁, hj₁⟩
    obtain ⟨x, hx⟩ := hij.free
    have ring_hom_ext_of_surjective_mod : GeneratingFieldBaseChange ((σ : Ω' →ₐ[ℂ] Ω').comp i).toRingHom (j₁.toRingHom.comp j) := by
      refine generating_base_change_of_adjoin _ _ (fun a => ?_) ?_ _ hx
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hij.comm, hj₁]
        rfl
      · rw [eq_top_iff]
        intro y _
        have hy : j₁.symm y ∈ adjoin Ω' (Set.range j) := hij.gen ▸ mem_top
        have := algebra_map_mem_adjoin σ.toRingEquiv.toRingHom j₁.toRingHom (fun c => hj₁ c) _ hy
        rw [← Set.range_comp] at this
        simpa using this
    exact (hμ Ω' F' i ((σ : Ω' →ₐ[ℂ] Ω').comp i) j (j₁.toRingHom.comp j) hij ring_hom_ext_of_surjective_mod).symm

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
