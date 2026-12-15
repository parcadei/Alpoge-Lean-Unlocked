module
public import P.MemRangeOfIsAlgebraic_M86551
public import P.ExistsGradedDerivationLift_M49041
public import P.FieldEmbeddingOfRelativeAlgebraicClosu_M99488

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace proper_flat_model_field_range_extension
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra base_field F]
  {a : L →+* base_field} {ψ : K →+* F}

abbrev hom_congruence_of_trace_nondegenerate (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* base_field) : Subfield F :=
  Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' Set.range a₃)

def induced_field_hom (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* base_field) : L₃ →+* hom_congruence_of_trace_nondegenerate ψ a₃ :=
  ((algebraMap base_field F).comp a₃).codRestrict _ fun x =>
    Subfield.subset_closure (Or.inr ⟨a₃ x, ⟨x, rfl⟩, rfl⟩)

def coordinate_transforms (ψ : K →+* F) {L₃ : Type} [Field L₃] (a₃ : L₃ →+* base_field) : K →+* hom_congruence_of_trace_nondegenerate ψ a₃ :=
  ψ.codRestrict _ fun x => Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

theorem coe_base_field_embedding {L₃ : Type} [Field L₃] (a₃ : L₃ →+* base_field) (x : L₃) :
    (induced_field_hom ψ a₃ x : F) = algebraMap base_field F (a₃ x) := rfl

theorem coordinate_transforms_is_compositum (hψ : ProperFlatModel a ψ) {L₃ : Type} [Field L₃] [Algebra L L₃]
    [FiniteDimensional L L₃] (a₃ : L₃ →+* base_field) (h₃ : a₃.comp (algebraMap L L₃) = a) :
    IsCompositum_1 (algebraMap L L₃) (algebraMap L K) (induced_field_hom ψ a₃) (coordinate_transforms ψ a₃) := by
  refine Neron_1.dedekind_domain_ideal_bound.place_bound_under_extension.field_embedding_of_relative_algebraic_closure _ _
    (mem_range_of_is_algebraic hψ) ?_ ?_
  · ext l
    change algebraMap base_field F (a₃ (algebraMap L L₃ l)) = ψ (algebraMap L K l)
    rw [← RingHom.comp_apply a₃, h₃]
    exact (RingHom.congr_fun hψ.1 l).symm
  · refine eq_top_iff.2 ((closure_preimage_generators_eq_top
      (Set.range ψ ∪ algebraMap base_field F '' Set.range a₃)).symm.le.trans (Subfield.closure_mono ?_))
    rintro z (⟨x, hx⟩ | ⟨c, ⟨y, rfl⟩, hc⟩)
    · exact Or.inr ⟨x, Subtype.ext hx⟩
    · exact Or.inl ⟨y, Subtype.ext hc⟩

theorem compositum_tower_compatibility_1 (hψ : ProperFlatModel a ψ) {L' K' : Type} [Field L'] [NumberField L'] [Field K']
    [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* base_field) (hab : a'.comp b = a)
    (h₁ : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (M : IntermediateField ℚ base_field) [FiniteDimensional ℚ M] (haM : ∀ l, a' l ∈ M) :
    ∃ f : K' →+* hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field),
      f.comp (algebraMap K K') = coordinate_transforms ψ (algebraMap M base_field) ∧
        IsCompositum_1 (a'.codRestrict M haM) (algebraMap L' K')
          (induced_field_hom ψ (algebraMap M base_field)) f := by
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  letI : Algebra L M := ((a'.codRestrict M haM).comp b).toAlgebra
  haveI : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite ℚ L M
  have h₂ :=
    coordinate_transforms_is_compositum hψ (algebraMap M base_field) (RingHom.ext fun l => RingHom.congr_fun hab l)
  refine Neron_1.equivariant_family_dedekind_ideal_bound.exists_graded_derivation_lift (a'.codRestrict M haM) _ _ h₁ h₂ ?_
  letI : Algebra L' M := (a'.codRestrict M haM).toAlgebra
  exact Module.Finite.of_restrictScalars_finite ℚ L' M

theorem exi_120 (a' : L →+* base_field) (T : Finset base_field) :
    ∃ M : IntermediateField ℚ base_field, FiniteDimensional ℚ M ∧ (∀ l, a' l ∈ M) ∧ ∀ c ∈ T, c ∈ M := by
  let f : L →ₐ[ℚ] base_field := a'.toRatAlgHom
  haveI : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (T : Set base_field)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  exact ⟨f.fieldRange ⊔ IntermediateField.adjoin ℚ (T : Set base_field), inferInstance,
    fun l => le_sup_left (α := IntermediateField ℚ base_field) ⟨l, rfl⟩,
    fun c hc =>
      le_sup_right (α := IntermediateField ℚ base_field) (IntermediateField.subset_adjoin ℚ _ hc)⟩

theorem compositum_embedding_compatibility (hψ : ProperFlatModel a ψ) {L' K' : Type} [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (a' : L' →+* base_field)
    (hab : a'.comp b = a)
    (h₁ : IsCompositum_1 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (ψ' : K' →+* F)
    (hK : ψ'.comp (algebraMap K K') = ψ)
    (hL : ψ'.comp (algebraMap L' K') = (algebraMap base_field F).comp a')
    {n : ℕ} {y : Fin n → K'} (hy : LinearIndependent L' y) : LinearIndependent base_field (ψ' ∘ y) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨M, hM, haM, h_le_8841⟩ := exi_120 a' (Finset.univ.image g)
  obtain ⟨f, hfK, hf⟩ := compositum_tower_compatibility_1 hψ b a' hab h₁ M haM
  have h_loc_13352 : ∀ z, (f z : F) = ψ' z := by
    intro z
    have htop :
        z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) := by
      rw [h₁.2.2]; exact Subfield.mem_top z
    refine RingHom.eqOn_field_closure (f := (hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)).subtype.comp f)
      (g := ψ') ?_ htop
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · change ((f.comp (algebraMap L' K') l : hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)) : F) = _
      rw [hf.1]
      exact (RingHom.congr_fun hL l).symm
    · change ((f.comp (algebraMap K K') k : hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)) : F) = _
      rw [hfK]
      exact (RingHom.congr_fun hK k).symm
  have hind := hf.2.1
  have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁] at hind
  letI : Algebra M (hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)) := (induced_field_hom ψ (algebraMap M base_field)).toAlgebra
  have hli := hind n y hy
  have hg' : ∑ i, algebraMap base_field F (g i) * ψ' (y i) = 0 := by
    simpa [Algebra.smul_def] using hg
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, h_le_8841 _ (Finset.mem_image_of_mem g
    (Finset.mem_univ i))⟩) (Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      coe_base_field_embedding, h_loc_13352] using hg')) i
  exact congrArg Subtype.val h0

public theorem intermediate_field_criterion_9 : finite_descent_condition := by
  intro L K F _ _ _ _ _ _ a ψ hψ
  refine ⟨fun S C => exists_finite_dimensional_field_containing_data hψ S C, ?_⟩
  intro L' _ _ b a' hab
  letI : Algebra L L' := b.toAlgebra
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  refine ⟨⟨hom_congruence_of_trace_nondegenerate ψ a', inferInstance, (induced_field_hom ψ a').toAlgebra, (coordinate_transforms ψ a').toAlgebra,
    coordinate_transforms_is_compositum hψ a' hab⟩, ?_⟩
  intro K' _ _ _ h₁
  let M : IntermediateField ℚ base_field := a'.toRatAlgHom.fieldRange
  haveI : FiniteDimensional ℚ M :=
    (AlgEquiv.ofInjectiveField a'.toRatAlgHom).toLinearEquiv.finiteDimensional
  have haM : ∀ l, a' l ∈ M := fun l => ⟨l, rfl⟩
  have h_lt_686 : Set.range (algebraMap M base_field) = Set.range a' := by
    ext y
    constructor
    · rintro ⟨⟨y', l, hl⟩, rfl⟩
      exact ⟨l, hl⟩
    · rintro ⟨l, rfl⟩
      exact ⟨⟨a' l, haM l⟩, rfl⟩
  have h_loc_13319 : hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field) = hom_congruence_of_trace_nondegenerate ψ a' := by
    simp only [hom_congruence_of_trace_nondegenerate, h_lt_686]
  obtain ⟨f, hfK, hf⟩ := compositum_tower_compatibility_1 hψ b a' hab h₁ M haM
  set ψ' : K' →+* F := (hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)).subtype.comp f with hψ'
  have hK' : ψ'.comp (algebraMap K K') = ψ :=
    RingHom.ext fun k => congrArg Subtype.val (RingHom.congr_fun hfK k)
  have hL' : ψ'.comp (algebraMap L' K') = (algebraMap base_field F).comp a' :=
    RingHom.ext fun l => congrArg Subtype.val (RingHom.congr_fun hf.1 l)
  have hsurj : ∀ x (hx : x ∈ hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)), ∃ z, f z = ⟨x, hx⟩ := by
    intro x hx
    have hmem : (⟨x, hx⟩ : hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field)) ∈ f.fieldRange := by
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_) (hf.2.2 ▸ Subfield.mem_top _)
      · rintro _ ⟨⟨m, l, hl⟩, rfl⟩
        refine ⟨algebraMap L' K' l, ?_⟩
        rw [← RingHom.comp_apply f, hf.1]
        exact congrArg (induced_field_hom ψ (algebraMap M base_field)) (Subtype.ext hl)
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, rfl⟩
    exact hmem
  refine ⟨ψ', ⟨hL', ?_, ?_⟩, hK', ?_⟩
  · have e₁ : (algebraMap L' K').toAlgebra = ‹Algebra L' K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap base_field F).toAlgebra = ‹Algebra base_field F› :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [e₁, e₂]
    intro n y hy
    exact compositum_embedding_compatibility hψ b a' hab h₁ ψ' hK' hL' hy
  · refine top_unique (hψ.2.2 ▸ Subfield.closure_mono (Set.union_subset_union_right _ ?_))
    rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K K' k, RingHom.congr_fun hK' k⟩
  · rw [show Subfield.closure (Set.range ψ ∪ algebraMap base_field F '' Set.range a') =
        hom_congruence_of_trace_nondegenerate ψ (algebraMap M base_field) from h_loc_13319.symm]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (f z).2
    · intro hx
      obtain ⟨z, hz⟩ := hsurj x hx
      exact ⟨z, congrArg Subtype.val hz⟩

end proper_flat_model_field_range_extension
end w_arith.AbelianHeights_1.Dual
