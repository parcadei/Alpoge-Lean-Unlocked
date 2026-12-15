import Mathlib
import R.ExistsAffineOpenNeighborhood_M21671
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem base_change_projection_comp (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (base_change_projection (c ≫ f) K ≫ c) ≫ f = base_change_projection_2 (c ≫ f) K ≫ spec_algebra_map k K := by
  rw [Category.assoc]
  exact pullback.condition

def base_change_morphism_1 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    stable_under_base_changed_endomorphism (c ≫ f) K ⟶ stable_under_base_changed_endomorphism f K :=
  pullback.lift (base_change_projection (c ≫ f) K ≫ c) (base_change_projection_2 (c ≫ f) K)
    (base_change_projection_comp f c K)

@[simp]
theorem base_change_map_fst (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    base_change_morphism_1 f c K ≫ base_change_projection f K = base_change_projection (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem base_change_map_snd (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    base_change_morphism_1 f c K ≫ base_change_projection_2 f K = base_change_projection_2 (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem property_of_pullback {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem base_change_projection_square (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (base_change_morphism_1 f c K) (base_change_projection (c ≫ f) K) (base_change_projection f K) c := by
  have h1 : IsPullback (base_change_projection_2 (c ≫ f) K) (base_change_projection (c ≫ f) K)
      (spec_algebra_map k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (spec_algebra_map k K)).flip
  have h2 : IsPullback (base_change_projection_2 f K) (base_change_projection f K) (spec_algebra_map k K) f :=
    (IsPullback.of_hasPullback f (spec_algebra_map k K)).flip
  refine IsPullback.of_right ?_ (base_change_map_fst f c K) h2
  rw [base_change_map_snd]
  exact h1

theorem etale_base_change_map (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (base_change_morphism_1 f c K) :=
  property_of_pullback (P := @Etale) (base_change_projection_square f c K) ‹Etale c›

instance etale_base_change_field (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (base_change_morphism_1 f c K) :=
  etale_base_change_map f c K

theorem surjective_base_change_map (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (base_change_morphism_1 f c K) :=
  property_of_pullback (P := @Surjective) (base_change_projection_square f c K) ‹Surjective c›

instance surjective_base_change_field (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (base_change_morphism_1 f c K) :=
  surjective_base_change_map f c K

theorem is_affine_base_change (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (stable_under_base_changed_endomorphism p K) := by
  have : IsAffineHom (base_change_projection p K) :=
    property_of_pullback (P := @IsAffineHom) (IsPullback.of_hasPullback p (spec_algebra_map k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := base_change_projection p K)

theorem affine_base_change_source (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (stable_under_base_changed_endomorphism (c ≫ f) K) :=
  is_affine_base_change (c ≫ f) K

private theorem reduced_of_reduced_stalks (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem reduced_stalk_of_open_immersion {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem reduced_of_stalk_cover {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (int_109 : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine reduced_of_reduced_stalks Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := int_109 i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem sigma_point_surjective {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem exists_pullback_point_snd {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem reduced_base_change_open_family (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (stable_under_base_changed_endomorphism f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (stable_under_base_changed_endomorphism (open_family_morphism X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (base_change_projection (open_family_morphism X U ≫ f) K) ≫
        base_change_morphism_1 f (open_family_morphism X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection (open_family_morphism X U ≫ f) K))
      (base_change_projection f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection (open_family_morphism X U ≫ f) K)).flip
      (base_change_projection_square f (open_family_morphism X U) K)
    rwa [coproduct_inclusion_comp_open_family X U i] at h
  refine reduced_of_stalk_cover
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection (open_family_morphism X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection (open_family_morphism X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection (open_family_morphism X U ≫ f) K) ≫
        base_change_morphism_1 f (open_family_morphism X U) K) :=
      property_of_pullback (P := @IsOpenImmersion) (hsq i) inferInstance
    exact reduced_stalk_of_open_immersion
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (base_change_projection (open_family_morphism X U ≫ f) K) ≫
        base_change_morphism_1 f (open_family_morphism X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := sigma_point_surjective (fun i => (U i).toScheme)
      ((base_change_projection (open_family_morphism X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := exists_pullback_point_snd (Sigma.ι (fun i => (U i).toScheme) i)
      (base_change_projection (open_family_morphism X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem base_change_stability_of_finite_type (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (stable_under_base_changed_endomorphism f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : stable_under_base_changed_endomorphism (c ≫ f) K ⟶ stable_under_base_changed_endomorphism f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (stable_under_base_changed_endomorphism (c ≫ f) K) ∧ IsReduced (stable_under_base_changed_endomorphism (c ≫ f) K) ∧
        LocallyOfFiniteType (base_change_projection_2 (c ≫ f) K) ∧
        QuasiCompact (base_change_projection_2 (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ base_change_projection_2 f K = base_change_projection_2 (c ≫ f) K ∧
        g ≫ base_change_projection f K = base_change_projection (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, h_loc_14748, h_loc_7411⟩ := exists_finite_affine_open_cover X
  have := hι
  have h_loc_20194 : IsAffine (open_family_scheme X U) := affine_open_family X U h_loc_14748
  have hsurj : Surjective (open_family_morphism X U) := surjective_open_family_morphism X U h_loc_7411
  have hqc : QuasiCompact (open_family_morphism X U ≫ f) := inferInstance
  have h_loc_9799 : IsAffine (stable_under_base_changed_endomorphism (open_family_morphism X U ≫ f) K) :=
    affine_base_change_source f (open_family_morphism X U) K
  refine ⟨open_family_scheme X U, open_family_morphism X U, base_change_morphism_1 f (open_family_morphism X U) K,
    h_loc_20194, inferInstance, inferInstance, hqc, inferInstance, hsurj, h_loc_9799,
    reduced_base_change_open_family f K U, ?_, ?_, inferInstance, inferInstance,
    base_change_map_snd f (open_family_morphism X U) K,
    base_change_map_fst f (open_family_morphism X U) K⟩
  · exact property_of_pullback (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (open_family_morphism X U ≫ f) (spec_algebra_map k K)).flip inferInstance
  · exact property_of_pullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback (open_family_morphism X U ≫ f) (spec_algebra_map k K)).flip inferInstance

end

end SchemeGeometry_7
