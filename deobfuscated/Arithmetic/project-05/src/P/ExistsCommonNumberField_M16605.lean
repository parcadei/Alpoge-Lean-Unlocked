import P.ExistsCommonNumberFieldExtension_M10715

namespace AbelianSetting_1.SemiAbelianExtension

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries_1.LogCotangent_1 Limits

noncomputable section

namespace arithmetic_geometry_condition_2

variable {K : Ground_1} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : SemiAbelianExtension K}
  {T : PolynomialGroupFunctor ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.WittCoordinateLift R ≃+ Additive (Over.mk (specMap_1 (algebraMap K R)) ⟶ G.X)}
  {o : Fin (r + 1)} (ho : T.AnalyticGroupCoordinatesAtOne o) (hψ : ring_relation_condition T ψ)

include hψ in
theorem mono_localization_to_function_field : Mono (localization_to_function_field ψ ho) :=
  ⟨fun {Z} g₁ g₂ h => Z.affineCover.hom_ext g₁ g₂ fun _ =>
    localization_cancel_right ho hψ _ _ ((Category.assoc _ _ _).trans
      ((congrArg (Z.affineCover.f _ ≫ ·) h).trans (Category.assoc _ _ _).symm))⟩

theorem top_le_preimage_coordinate_open_1 : ⊤ ≤ localization_to_function_field ψ ho ⁻¹ᵁ coordinate_open hψ o :=
  (coordinate_open_iff_etale_solution hψ (affine_chart_witt_lift ho) o).2 ⟨_, etale_solution_upper_triangular ho⟩

theorem exists_common_number_field {A : CommRingCat} (f : Spec A ⟶ G.X.left) (hf : ⊤ ≤ f ⁻¹ᵁ coordinate_open hψ o) :
    ∃ g : Spec A ⟶ Spec (.of (affine_chart_to_sections ρ o)), g ≫ localization_to_function_field ψ ho = f := by
  letI := point_algebra f
  have hP := filtered_witt_construction_compatibility (ψ := ψ) f (point_algebra_compatibility f)
  obtain ⟨y, hy⟩ := (coordinate_open_iff_etale_solution hψ (filtered_witt_construction (ψ := ψ) f (point_algebra_compatibility f)) o).1 (by rw [hP]; exact hf)
  exact ⟨_, (etale_reindex_comp_localization ho hψ hy).symm.trans hP⟩

theorem top_le_preimage_coordinate_open {Y : Scheme} (f : Y ⟶ (coordinate_open hψ o).toScheme) :
    ⊤ ≤ (f ≫ (coordinate_open hψ o).ι) ⁻¹ᵁ coordinate_open hψ o := by
  rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]
  exact le_rfl

def to_affine_spec {A : CommRingCat} (f : Spec A ⟶ (coordinate_open hψ o).toScheme) : Spec A ⟶ Spec (.of (affine_chart_to_sections ρ o)) :=
  (exists_common_number_field ho hψ (f ≫ (coordinate_open hψ o).ι) (top_le_preimage_coordinate_open hψ f)).choose

theorem to_affine_spec_comp_localization {A : CommRingCat} (f : Spec A ⟶ (coordinate_open hψ o).toScheme) :
    to_affine_spec ho hψ f ≫ localization_to_function_field ψ ho = f ≫ (coordinate_open hψ o).ι :=
  (exists_common_number_field ho hψ (f ≫ (coordinate_open hψ o).ι) (top_le_preimage_coordinate_open hψ f)).choose_spec

def coordinate_open_to_affine_chart : (coordinate_open hψ o).toScheme ⟶ Spec (.of (affine_chart_to_sections ρ o)) :=
  (coordinate_open hψ o).toScheme.affineCover.glueMorphisms 
    (fun i => to_affine_spec ho hψ ((coordinate_open hψ o).toScheme.affineCover.f i)) fun i k => by
    haveI := mono_localization_to_function_field ho hψ
    refine (cancel_mono (localization_to_function_field ψ ho)).1 ((Category.assoc _ _ _).trans ?_)
    refine ((congrArg (pullback.fst _ _ ≫ ·) (to_affine_spec_comp_localization ho hψ _)).trans ?_).trans (Category.assoc _ _ _).symm
    refine (pullback.condition_assoc _).trans ?_
    exact (congrArg (pullback.snd _ _ ≫ ·) (to_affine_spec_comp_localization ho hψ _)).symm

theorem localization_comp_eq_open_inclusion : coordinate_open_to_affine_chart ho hψ ≫ localization_to_function_field ψ ho = (coordinate_open hψ o).ι :=
  Scheme.Cover.hom_ext (coordinate_open hψ o).toScheme.affineCover _ _ fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ localization_to_function_field ψ ho) (Scheme.Cover.ι_glueMorphisms _ _ _ i)).trans
      (to_affine_spec_comp_localization ho hψ _))

theorem range_localization_subset_open : Set.range (localization_to_function_field ψ ho) ⊆ Set.range (coordinate_open hψ o).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨b, rfl⟩
  exact top_le_preimage_coordinate_open_1 ho hψ (show b ∈ ⊤ from trivial)

include ho in
theorem is_affine_open_coordinate_open : IsAffineOpen (coordinate_open hψ o) := by
  haveI := mono_localization_to_function_field ho hψ
  let u := IsOpenImmersion.lift (coordinate_open hψ o).ι (localization_to_function_field ψ ho) (range_localization_subset_open ho hψ)
  have hu : u ≫ (coordinate_open hψ o).ι = localization_to_function_field ψ ho := IsOpenImmersion.lift_fac _ _ _
  have h₁ : coordinate_open_to_affine_chart ho hψ ≫ u = 𝟙 _ := by
    rw [← cancel_mono (coordinate_open hψ o).ι, Category.assoc, hu, localization_comp_eq_open_inclusion, Category.id_comp]
  have h₂ : u ≫ coordinate_open_to_affine_chart ho hψ = 𝟙 _ := by
    rw [← cancel_mono (localization_to_function_field ψ ho), Category.assoc, localization_comp_eq_open_inclusion, hu, Category.id_comp]
  haveI : IsIso (coordinate_open_to_affine_chart ho hψ) := ⟨⟨u, h₁, h₂⟩⟩
  exact IsAffine.of_isIso (coordinate_open_to_affine_chart ho hψ)

end arithmetic_geometry_condition_2

end

end AbelianSetting_1.SemiAbelianExtension
