import P.RationalAdjointSpan_M74189

noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialBaseChange_4
open IntermediateFieldIndependence_2

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def exists_adjoin_lift (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem algebra_map_adjoin_lift (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (exists_adjoin_lift h a) = algebraMap R₁ E a := (h a).choose_spec

theorem is_algebraic_of_subalgebra_inclusion (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (exists_adjoin_lift h), (Polynomial.map_ne_zero_iff (exists_adjoin_lift h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (exists_adjoin_lift h) = algebraMap R₁ E := RingHom.ext fun a => algebra_map_adjoin_lift h a
  rw [hc]
  exact he

theorem transcendental_of_scalar_restriction (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (is_algebraic_of_subalgebra_inclusion h ha)

end

end PolynomialBaseChange_4

open PolynomialBaseChange_4 in
theorem polynomial_identity_of_valuation_and_bound : auxiliary_core_condition := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, h_loc_4980, hB⟩ := exists_isTranscendenceBasis_superset hind
  have h_mem_951 : τ ∈ B := h_loc_4980 rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, h_mem_951⟩ : B)}ᶜ with hS0
  have h_le_5602 : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, h_mem_951⟩ : B)).1 hB.1).2
  have h_loc_4509 : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 h_le_5602
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have h_monic_23 : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have h_mem_1091 : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have h_mem_2107 : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have h_loc_17044 : Transcendental K' τ := transcendental_of_scalar_restriction (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), h_mem_2107 a a.2⟩, rfl⟩) h_loc_4509
  set h_loc_19327 := algebraicClosure K' ℂ with h_lt_325
  have h_le_35 : Transcendental h_loc_19327 τ := fun ha => h_loc_17044 (ha.restrictScalars K')
  have h_mem_2256 : ∀ x ∈ K', x ∈ h_loc_19327 := fun x hx => h_loc_19327.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := h_loc_19327.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ h_loc_19327 := fun x => Iff.rfl
  have h_loc_7322 : IsAlgClosed h_loc_19327 := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (h_mem_2256 _ (h_monic_23 _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact h_loc_7322
  · exact transcendental_of_scalar_restriction (R₂ := h_loc_19327) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) h_le_35
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => is_algebraic_of_subalgebra_inclusion (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (h_mem_2256 _ (h_monic_23 _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (h_mem_2256 _ (h_mem_1091 _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end w_arith.EffectiveForm_1
