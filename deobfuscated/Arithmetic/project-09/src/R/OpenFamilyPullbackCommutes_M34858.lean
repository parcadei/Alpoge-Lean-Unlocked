import Mathlib
import R.ExistsAffineOpenNeighborhood_M21671

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7

universe u

private theorem reduced_of_open_cover {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem exists_sigma_point {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem quasi_compact_to_spec_field {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have polynomial_compatibility_6 : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [polynomial_compatibility_6]
    simpa using isCompact_univ

private theorem quasi_compact_of_finite_type_source {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun tuple_valuation_approximation_condition hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' tuple_valuation_approximation_condition)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem reduced_open_family_pullback (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (open_family_morphism Y U)) := by
  refine reduced_of_open_cover
    (fun i => pullback.fst (pullback.snd g' (open_family_morphism Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have h_loc_16264 : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ open_family_morphism Y U) := by
      rw [coproduct_inclusion_comp_open_family]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ open_family_morphism Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ open_family_morphism Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (open_family_morphism Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      exists_sigma_point (fun j => (U j).toScheme)
        ((pullback.snd g' (open_family_morphism Y U)).base x)
    obtain ⟨z, coordinate_height_bound_one, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (open_family_morphism Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, coordinate_height_bound_one⟩

theorem compact_open_family_pullback (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (open_family_morphism Y U)) := by
  have : IsAffine (open_family_scheme Y U) := affine_open_family Y U hU
  have : CompactSpace ↥(open_family_scheme Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (open_family_morphism Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (open_family_morphism Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem affine_open_family_pullback {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (open_family_morphism Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (open_family_morphism Y U) ≫ q = s := by
  have : QuasiCompact g' := quasi_compact_of_finite_type_source q g'
  have : IsReduced (pullback g' (open_family_morphism Y U)) :=
    reduced_open_family_pullback Y U W' g'
  have : CompactSpace ↥(pullback g' (open_family_morphism Y U)) :=
    compact_open_family_pullback Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (open_family_morphism Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (open_family_morphism Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (open_family_morphism Y U) ≫ q) :=
    quasi_compact_to_spec_field _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, abv_100, h7⟩ :=
    exists_reduced_affine_model (pullback g' (open_family_morphism Y U))
      (pullback.fst g' (open_family_morphism Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, abv_100, h7⟩

theorem etale_comp_pullback_fst (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (open_family_morphism Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (open_family_morphism Y U)) := by
  have : Etale (pullback.fst g' (open_family_morphism Y U)) := inferInstance
  infer_instance

theorem etale_comp_pullback_snd (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (open_family_morphism Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (open_family_morphism Y U)) := by
  have : Etale (pullback.snd g' (open_family_morphism Y U)) := inferInstance
  infer_instance

theorem surjective_comp_pullback_fst (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (open_family_morphism Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (open_family_morphism Y U)) := by
  have := surjective_open_family_morphism Y U hU
  have : Surjective (pullback.fst g' (open_family_morphism Y U)) := inferInstance
  infer_instance

theorem surjective_comp_pullback_snd (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (open_family_morphism Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (open_family_morphism Y U)) := by
  have : Surjective (pullback.snd g' (open_family_morphism Y U)) := inferInstance
  infer_instance

theorem open_family_pullback_commutes (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (open_family_morphism Y U)) :
    r ≫ pullback.fst g' (open_family_morphism Y U) ≫ g' =
      r ≫ pullback.snd g' (open_family_morphism Y U) ≫ open_family_morphism Y U := by
  rw [pullback.condition]

end SchemeGeometry_7
