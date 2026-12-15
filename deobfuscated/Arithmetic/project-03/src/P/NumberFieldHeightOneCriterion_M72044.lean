module
public import P.ValuationEqExpNegOfOrderEq_M16539
public import P.IntegralExtensionComparison_M32284
public import P.ExistsGradedDerivationLift_M49041
public import P.FieldEmbeddingOfRelativeAlgebraicClosu_M99488

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
open NumberField IsDedekindDomain Module

private lemma ideal_under_eq_of_is_above {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B]
    [Algebra A B] (v : HeightOneSpectrum (𝓞 A)) (Q : HeightOneSpectrum (𝓞 B)) (h : IsAbovePlace_1 v Q) :
    Q.asIdeal.under (𝓞 A) = v.asIdeal := by
  ext x
  rw [Ideal.under, Ideal.mem_comap, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := B),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := A)]
  exact h x

theorem number_field_height_one_criterion : exists_common_place_above_in_compositum := by
  intro L K _ _ _ _ L₁ K₁ _ _ _ _ _ _ L₃ K₃ _ _ _ _ _ _ _ _ _ w w₁ w₃ halg hK₁ hinj hadj hw₁ hw₃
  classical
  have h_loc_14332 := ideal_under_eq_of_is_above w w₁ hw₁
  obtain ⟨F, _, _, ι, ι₂, w₄, e₀, hι, h_lt_1109, he₀, h_loc_11950⟩ :=
    AbelianHeightPlaces.exists_common_place_extension (K := L) (L := L₁) w w₁ h_loc_14332 (L'' := L₃) w₃ hw₃
  have h_loc_1699 : ∀ x : K, IsIntegral L x → x ∈ Set.range (algebraMap L K) := fun x hx => halg x hx.isAlgebraic
  letI : Algebra L₁ F := ι₂.toAlgebra
  obtain ⟨padic_subfield, _, _, _, _, _, _, κ, -, h_arg_9168, h_mem_1116, h_le_6337⟩ :=
    AbelianHeightPlaces.integral_extension_comparison (K := L) (L := L₁) (algebraMap K K₁) hK₁ h_loc_1699 hadj ι ι₂ hι
  letI : Algebra L F := (ι₂.comp (algebraMap L L₁)).toAlgebra
  haveI : IsScalarTower L L₁ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite ℚ L F
  haveI : FiniteDimensional L₁ F := Module.Finite.of_restrictScalars_finite ℚ L₁ F
  set φ : K →+* padic_subfield := (algebraMap K₁ padic_subfield).comp (algebraMap K K₁) with hφ
  have hL₁ : ∀ l : L₁, algebraMap K₁ padic_subfield (algebraMap L₁ K₁ l) = algebraMap F padic_subfield (ι₂ l) := fun l => by
    rw [← IsScalarTower.algebraMap_apply L₁ K₁ padic_subfield, IsScalarTower.algebraMap_apply L₁ F padic_subfield]
    rfl
  have hgen : Subfield.closure (Set.range (algebraMap F padic_subfield) ∪ Set.range φ) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K₁) ∪ Set.range (algebraMap K K₁)) ≤
        (Subfield.closure (Set.range (algebraMap F padic_subfield) ∪ Set.range φ)).comap (algebraMap K₁ padic_subfield) := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨ι₂ l, (hL₁ l).symm⟩)
      · exact Subfield.subset_closure (Or.inr ⟨k, rfl⟩)
    rw [hK₁.2.2] at hle
    have hsub : Set.range (algebraMap K₁ padic_subfield) ⊆ Subfield.closure (Set.range (algebraMap F padic_subfield) ∪ Set.range φ) := by
      rintro _ ⟨y, rfl⟩
      exact hle (Subfield.mem_top y)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin F (Set.range (algebraMap K₁ padic_subfield)) := by
      rw [h_arg_9168]
      trivial
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    exact (Subfield.closure_le.2 (Set.union_subset (fun x hx => Subfield.subset_closure (Or.inl hx)) hsub)) hz
  have hpq : (algebraMap F padic_subfield).comp (algebraMap L F) = φ.comp (algebraMap L K) := by
    ext x
    have h1 := RingHom.congr_fun hK₁.1 x
    simp only [RingHom.comp_apply] at h1
    simp only [RingHom.comp_apply, φ, h1, hL₁]
    rfl
  have hc1 : IsCompositum_1 ((algebraMap L₁ F).comp (algebraMap L L₁)) (algebraMap L K) (algebraMap F padic_subfield) φ :=
    dedekind_domain_ideal_bound.place_bound_under_extension.field_embedding_of_relative_algebraic_closure (algebraMap F padic_subfield) φ halg hpq hgen
  obtain ⟨f, h_loc_13352, hfc⟩ := equivariant_family_dedekind_ideal_bound.exists_graded_derivation_lift (K := L) (L := L₁) (algebraMap L₁ F) (algebraMap F padic_subfield) φ
    hK₁ hc1 inferInstance
  have hfeq : f = algebraMap K₁ padic_subfield := by
    apply RingHom.eq_of_eqOn_subfield_top
    rw [← hK₁.2.2]
    apply RingHom.eqOn_field_closure
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · have h1 := RingHom.congr_fun hfc.1 l
      simp only [RingHom.comp_apply] at h1
      rw [h1, hL₁]
      rfl
    · have h1 := RingHom.congr_fun h_loc_13352 k
      simp only [RingHom.comp_apply] at h1
      exact h1
  rw [hfeq] at hfc
  letI : Algebra L₃ F := ι.toAlgebra
  letI : Algebra K padic_subfield := φ.toAlgebra
  letI : Algebra K₃ padic_subfield := κ.toAlgebra
  letI : Algebra L₃ padic_subfield := ((algebraMap F padic_subfield).comp ι).toAlgebra
  have h_loc_18391 : IsAbovePlace_1 w₃ w₄ := by
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have hc' : ι c ≠ 0 := (_root_.map_ne_zero _).2 hc
    change w₄.valuation F (ι c) < 1 ↔ _
    rw [valuation_subring_lt_one_iff _ hc', valuation_subring_lt_one_iff _ hc, h_loc_11950 c]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor
    · intro h
      by_contra h'
      push_neg at h'
      nlinarith
    · intro h
      positivity
  exact ⟨F, padic_subfield, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun x => (hι x).symm, inferInstance, inferInstance,
    IsScalarTower.of_algebraMap_eq fun _ => rfl, IsScalarTower.of_algebraMap_eq fun _ => rfl,
    IsScalarTower.of_algebraMap_eq fun x => (h_le_6337 x).symm, IsScalarTower.of_algebraMap_eq fun x => (h_mem_1116 x).symm,
    w₄, fun c => h_lt_1109 c, h_loc_18391, hc1, hfc⟩

end w_arith.AbelianHeights_1.Neron_1.number_ring_condition_3
