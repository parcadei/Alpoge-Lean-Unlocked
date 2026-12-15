module
public import P.ExistsGradedDerivationLift_M49041
public import P.ExistsCommonNumberFieldExtension_M01003

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1
open NumberField Module

public theorem dedekind_log_bound_1 : equivariant_family_dedekind_ideal_bound := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ ψ m m' hC hx hf hs
  classical
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have complex_function_pairing : ∀ (L'' E'' : Type) [Field L''] [Field E''] [Algebra L'' E''] [Algebra E E'']
      [Algebra E' E''], (algebraMap E' E'').comp ψ = algebraMap E E'' →
        m'.base_change_volume_form L'' E'' = m.base_change_volume_form L'' E'' := by
    intro L'' E'' _ _ _ _ _ h
    have h' : ∀ e, algebraMap E' E'' (ψ e) = algebraMap E E'' e := fun e => congrArg (· e) h
    simp only [AffineFunctionFieldModel.base_change_volume_form, hf, hx, h']
  have hdesc : ∀ (L₁ : Type) [Field L₁] [NumberField L₁] (a' : L →+* L₁) (L'' E'' : Type) [Field L'']
      [NumberField L''] [Field E''] [Algebra L'' E''] [Algebra E E''] (b : L₁ →+* L''),
      IsCompositum_1 (b.comp (a'.comp (algebraMap K L))) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') → ∃ f : E' →+* E'', f.comp ψ = algebraMap E E'' ∧
          IsCompositum_1 (b.comp a') (algebraMap L E') (algebraMap L'' E'') f := by
    intro L₁ _ _ a' L'' E'' _ _ _ _ _ b hc
    have hj : letI := (b.comp a').toAlgebra; FiniteDimensional L L'' := by
      letI := (b.comp a').toAlgebra
      haveI : IsScalarTower ℚ L L'' := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      exact Module.Finite.of_restrictScalars_finite ℚ L L''
    exact equivariant_family_dedekind_ideal_bound.exists_graded_derivation_lift (b.comp a') (algebraMap L'' E'') (algebraMap E E'') hC hc hj
  have h_loc_3218 : ∀ (P Q : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      (∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L''), P L'' s → Q L'' s) →
      Eventually_1 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_1 L'' (𝓞 L'') (m'.base_change_volume_form L'' E''))) →
      Eventually_1 K E (fun L'' E'' _ _ _ _ _ =>
        Q L'' (smoothMultipliers_1 L'' (𝓞 L'') (m.base_change_volume_form L'' E''))) := by
    rintro P Q hPQ ⟨L₁, _, _, a', h⟩
    refine ⟨L₁, inferInstance, inferInstance, a'.comp (algebraMap K L), ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    obtain ⟨f, h_loc_13352, hf'⟩ := hdesc L₁ a' L'' E'' b hc
    letI : Algebra E' E'' := f.toAlgebra
    have := h L'' E'' b hf'
    beta_reduce at this
    rw [complex_function_pairing L'' E'' h_loc_13352] at this
    exact hPQ _ _ this
  have height_linear_forms_le : ∀ (P : ∀ (L'' : Type) [Field L''] [NumberField L''], Set L'' → Prop),
      Eventually_1 K E (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_1 L'' (𝓞 L'') (m.base_change_volume_form L'' E''))) →
      Eventually_1 L E' (fun L'' E'' _ _ _ _ _ =>
        P L'' (smoothMultipliers_1 L'' (𝓞 L'') (m'.base_change_volume_form L'' E''))) := by
    rintro P ⟨L₁, _, _, a, h⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := equivariant_family_dedekind_ideal_bound.exists_common_number_field_extension (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, ?_⟩
    intro L'' E'' _ _ _ _ _ b hc
    letI : Algebra E E'' := ((algebraMap E' E'').comp ψ).toAlgebra
    have hc' : IsCompositum_1 ((b.comp i₁).comp a) (algebraMap K E) (algebraMap L'' E'')
        (algebraMap E E'') := by
      have := equivariant_family_dedekind_ideal_bound.compositum_comp hC hc
      rw [RingHom.comp_assoc, hi, ← RingHom.comp_assoc] at this
      exact this
    have := h L'' E'' (b.comp i₁) hc'
    beta_reduce at this ⊢
    rw [← complex_function_pairing L'' E'' rfl] at this
    exact this
  have exists_weighted_homogeneous_monic_relation : ∀ (L'' : Type) [Field L''] [NumberField L''] (s : Set L'') (H : ℝ),
      model_height_condition m' s H ↔ model_height_condition m s H := by
    intro L'' _ _ s H
    have h_loc_1904 : (∑ t : L →+* ℂ, Real.log (m'.archimedean_contribution t).toReal / 2) / finrank ℚ L =
        (∑ t : K →+* ℂ, Real.log (m.archimedean_contribution t).toReal / 2) / finrank ℚ K := by
      simp only [hs]
      exact equivariant_family_dedekind_ideal_bound.embedding_average_eq fun t => Real.log (m.archimedean_contribution t).toReal / 2
    unfold model_height_condition
    rw [h_loc_1904]
  exact ⟨⟨fun h => h_loc_3218 (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) (fun _ _ _ s => ∃ c ∈ s, c ≠ 0)
      (fun _ _ _ _ h => h) h, fun h => height_linear_forms_le (fun _ _ _ s => ∃ c ∈ s, c ≠ 0) h⟩,
    fun H h => h_loc_3218 (fun _ _ _ s => model_height_condition m' s H) (fun _ _ _ s => model_height_condition m s H)
      (fun L'' _ _ s h => (exists_weighted_homogeneous_monic_relation L'' s H).1 h) h⟩

end w_arith.AbelianHeights_1.Neron_1
