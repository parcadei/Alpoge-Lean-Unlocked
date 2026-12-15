import Mathlib
import R.IsPullbackSigma_M16686

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SchemeGeometry_7

private def scheme_pair (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def pair_morphism {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, scheme_pair X₁ X₂ i ⟶ scheme_pair Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def scheme_pair_map {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, scheme_pair X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def binary_family_inl (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ scheme_pair X₁ X₂ :=
  Limits.Sigma.ι (scheme_pair X₁ X₂) ⟨true⟩

private noncomputable def binary_family_inr (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ scheme_pair X₁ X₂ :=
  Limits.Sigma.ι (scheme_pair X₁ X₂) ⟨false⟩

private theorem inl_sigma_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    binary_family_inl X₁ X₂ ≫ Limits.Sigma.desc (scheme_pair_map f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (scheme_pair_map f₁ f₂) ⟨true⟩

private theorem inr_sigma_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    binary_family_inr X₁ X₂ ≫ Limits.Sigma.desc (scheme_pair_map f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (scheme_pair_map f₁ f₂) ⟨false⟩

private theorem sigma_inl_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    binary_family_inl P₁ P₂ ≫ Limits.Sigma.map (pair_morphism a₁ a₂) = a₁ ≫ binary_family_inl X₁ X₂ :=
  Limits.Sigma.ι_map (pair_morphism a₁ a₂) ⟨true⟩

private theorem sigma_inr_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    binary_family_inr P₁ P₂ ≫ Limits.Sigma.map (pair_morphism a₁ a₂) = a₂ ≫ binary_family_inr X₁ X₂ :=
  Limits.Sigma.ι_map (pair_morphism a₁ a₂) ⟨false⟩

private theorem sigma_hom_ext {X₁ X₂ Z : Scheme.{u}} (f g : (∐ scheme_pair X₁ X₂) ⟶ Z)
    (ht : binary_family_inl X₁ X₂ ≫ f = binary_family_inl X₁ X₂ ≫ g)
    (hf : binary_family_inr X₁ X₂ ≫ f = binary_family_inr X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def binary_coproduct_iso (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ scheme_pair X₁ X₂ where
  hom := coprod.desc (binary_family_inl X₁ X₂) (binary_family_inr X₁ X₂)
  inv := Limits.Sigma.desc (scheme_pair_map (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, inl_sigma_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, inr_sigma_desc, Category.comp_id]
  inv_hom_id := by
    apply sigma_hom_ext
    · rw [← Category.assoc, inl_sigma_desc, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, inr_sigma_desc, coprod.inr_desc, Category.comp_id]

private theorem coproduct_iso_hom (X₁ X₂ : Scheme.{u}) :
    (binary_coproduct_iso X₁ X₂).hom = coprod.desc (binary_family_inl X₁ X₂) (binary_family_inr X₁ X₂) := rfl

private noncomputable def iso_coprod_initial_right (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem coprod_initial_right_iso_hom (P : Scheme.{u}) :
    (iso_coprod_initial_right P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def iso_coprod_initial_left (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem coprod_initial_left_iso_hom (P : Scheme.{u}) :
    (iso_coprod_initial_left P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def initial_of_empty {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem pullback_of_iso_transport {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {padic_complex_valuation_fst : P' ⟶ X'} {snd_padic_complex_valuation : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (component_mul_projection_apply : P' ≅ P) (residue_coordinate_1 : X' ≅ X)
    (h1 : padic_complex_valuation_fst ≫ residue_coordinate_1.hom = component_mul_projection_apply.hom ≫ fst) (h2 : residue_coordinate_1.hom ≫ f = f')
    (h3 : component_mul_projection_apply.hom ≫ snd = snd_padic_complex_valuation) : IsPullback padic_complex_valuation_fst snd_padic_complex_valuation f' g := by
  have norm_sub_sq_le : CommSq residue_coordinate_1.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback residue_coordinate_1.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso norm_sub_sq_le
  have rational_function_derivation_identity := h.paste_horiz hX
  have card_self_prod_le : CommSq component_mul_projection_apply.hom (component_mul_projection_apply.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback component_mul_projection_apply.hom (component_mul_projection_apply.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso card_self_prod_le
  have rat_func_derivation_identity := hP.paste_horiz rational_function_derivation_identity
  have hfst : padic_complex_valuation_fst = component_mul_projection_apply.hom ≫ fst ≫ residue_coordinate_1.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using rat_func_derivation_identity

theorem coproduct_is_pullback {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (pair_morphism a₁ a₂ i) (scheme_pair_map b₁ b₂ i) (scheme_pair_map f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := is_pullback_sigma u (scheme_pair X₁ X₂) (scheme_pair P₁ P₂)
      (pair_morphism a₁ a₂) (scheme_pair_map b₁ b₂) (scheme_pair_map f₁ f₂) hsq
  have decode_assignment : coprod.map a₁ a₂ ≫ (binary_coproduct_iso X₁ X₂).hom
      = (binary_coproduct_iso P₁ P₂).hom ≫ Limits.Sigma.map (pair_morphism a₁ a₂) := by
    simp only [coproduct_iso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, sigma_inl_map]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, sigma_inr_map]
  have E2 : (binary_coproduct_iso X₁ X₂).hom ≫ Limits.Sigma.desc (scheme_pair_map f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [coproduct_iso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, inl_sigma_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, inr_sigma_desc, coprod.inr_desc]
  have indexed_polynomial_row : (binary_coproduct_iso P₁ P₂).hom ≫ Limits.Sigma.desc (scheme_pair_map b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [coproduct_iso_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, inl_sigma_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, inr_sigma_desc, coprod.inr_desc]
  exact pullback_of_iso_transport key (binary_coproduct_iso P₁ P₂) (binary_coproduct_iso X₁ X₂) decode_assignment E2 indexed_polynomial_row

theorem is_pullback_coprod_desc {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (coproduct_is_pullback a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem is_pullback_initial_of_empty {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have h_loc_8421 : IsInitial s.pt := initial_of_empty (h s.pt s.fst s.snd s.condition)
  refine ⟨h_loc_8421.to _, h_loc_8421.hom_ext _ _, h_loc_8421.hom_ext _ _, ?_⟩
  intro m _ _
  exact h_loc_8421.hom_ext _ _

theorem coproduct_pullback_of_disjoint {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have h_loc_17942 : IsPullback (initial.to F) (initial.to Y') r u :=
    is_pullback_initial_of_empty r u hF
  have key := coproduct_is_pullback a (initial.to F) b (initial.to Y') q r u hsq h_loc_17942
  have decode_assignment : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (iso_coprod_initial_right P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, coprod_initial_right_iso_hom, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have indexed_polynomial_row : (iso_coprod_initial_right P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [coprod_initial_right_iso_hom, coprod.inl_desc]
  exact pullback_of_iso_transport key (iso_coprod_initial_right P) (Iso.refl (X ⨿ F)) decode_assignment E2 indexed_polynomial_row

theorem is_pullback_inl_of_disjoint {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have h_loc_17942 : IsPullback (initial.to F) (initial.to Y') r u :=
    is_pullback_initial_of_empty r u hF
  have key := coproduct_is_pullback (initial.to F) a (initial.to Y') b r q u h_loc_17942 hsq
  have decode_assignment : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (iso_coprod_initial_left P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, coprod_initial_left_iso_hom, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have indexed_polynomial_row : (iso_coprod_initial_left P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [coprod_initial_left_iso_hom, coprod.inr_desc]
  exact pullback_of_iso_transport key (iso_coprod_initial_left P) (Iso.refl (F ⨿ X)) decode_assignment E2 indexed_polynomial_row

end SchemeGeometry_7
