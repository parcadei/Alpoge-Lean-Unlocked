module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39

theorem algebraic_independence_transfer {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra base_field ℂ]

theorem algebraic_independent_of_range_subset {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField base_field ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact algebraic_independence_transfer (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem algebraic_independent_bot {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent base_field t) :
    AlgebraicIndependent (⊥ : IntermediateField base_field ℂ) t := by
  refine algebraic_independence_transfer (IntermediateField.botEquiv base_field ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv base_field ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv base_field ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra base_field ℂ] in
theorem algebra_map_mem_adjoin {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra base_field F] [Algebra base_field Φ]
    [Algebra base_field Ω] (i₁ i₂ : F →ₐ[base_field] Φ) (l : Φ →ₐ[base_field] Ω)
    (h : IntermediateField.adjoin base_field (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin base_field (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin base_field (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin base_field (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin base_field (Set.range i₁ ∪ Set.range i₂))

theorem local_section_matrix_bound (h₀ : independent_triple_valuation_condition) {F : Type} [Field F] [Algebra base_field F] {g : ℕ}
    {T : Fin g → F} (hT : Dua_100 base_field T) (b b' : F →ₐ[base_field] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : compatible_field_embeddings b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower base_field F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin base_field (Set.range T)) F := hT.2
  exact h₀ base_field F F ℂ b g T inferInstance h

end w_arith.AbelianHeights_1.RelativeForm_1.ArithmeticBasis
