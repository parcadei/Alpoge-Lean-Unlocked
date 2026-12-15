import Mathlib
import R.BlowupSequenceOpenCover_M27865
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry_7

namespace BlowupSequenceOpenCover

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : BlowupSequence_1 X}

private theorem support_vanishing_ideal {Y : Scheme.{u}} (Z : Closeds ↥Y) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem comap_vanishing_ideal {Y T : Scheme.{u}} (g : T ⟶ Y)
    [IsOpenImmersion g] (Z : Closeds ↥Y) (W : Closeds ↥T)
    (hW : (W : Set ↥T) = g.base ⁻¹' (Z : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap g
      = Scheme.IdealSheafData.vanishingIdeal W := by
  have h_loc_1568 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap g := by
    refine Scheme.IdealSheafData.ext (funext fun U => ?_)
    rw [Scheme.IdealSheafData.radical_ideal,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact ((PrimeSpectrum.isRadical_vanishingIdeal _).comap _).radical
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap g).support = W := by
    rw [Scheme.IdealSheafData.support_comap, support_vanishing_ideal]
    exact TopologicalSpace.Closeds.ext hW.symm
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, h_loc_1568]

private theorem local_coordinates_equiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R)
    (h : local_coordinate_condition R n x) :
    local_coordinate_condition S n (fun i => e (x i)) := by
  unfold local_coordinate_condition at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · have hmax : Ideal.comap (e : R →+* S) (IsLocalRing.maximalIdeal S)
        = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective (e : R →+* S) e.surjective)
    have hm : Ideal.map (e : R →+* S) (IsLocalRing.maximalIdeal R)
        = IsLocalRing.maximalIdeal S := by
      rw [← hmax]
      exact Ideal.map_comap_of_surjective (e : R →+* S) e.surjective _
    have h_loc_2541 : Ideal.span (Set.range fun i => e (x i))
        = Ideal.map (e : R →+* S) (Ideal.span (Set.range x)) := by
      rw [Ideal.map_span]
      congr 1
      ext b
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨x i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [h_loc_2541, h1, hm]
  · rw [h2]
    exact ringKrullDim_eq_of_ringEquiv e

private theorem local_coordinates_congr {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (n : ℕ) (x : Fin n → R) (y : Fin n → S)
    (hxy : ∀ i, e (x i) = y i) (h : local_coordinate_condition R n x) :
    local_coordinate_condition S n y := by
  have hy : y = fun i => e (x i) := (funext fun i => hxy i).symm
  subst hy
  exact local_coordinates_equiv e n x h

private theorem surjective_iso_inv {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨(CommRingCat.Hom.hom e.hom) a, ?_⟩
  simp

private theorem presheaf_map_eq_to_hom_germ {T : Scheme.{u}} {U V : T.Opens}
    (h : Opposite.op U = Opposite.op V) (z : ↥T) (hz : z ∈ U) (hz' : z ∈ V) :
    T.presheaf.map (eqToHom h) ≫ T.presheaf.germ V z hz' = T.presheaf.germ U z hz := by
  have h' : U = V := congrArg Opposite.unop h
  subst h'
  simp

private theorem open_immersion_app_iso_inv_germ {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_ne_zero_105 : g.base z ∈ (g ''ᵁ U : Y.Opens)) :
    (Scheme.Hom.appIso g U).inv ≫ Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_105 ≫
        Scheme.Hom.stalkMap g z = T.presheaf.germ U z hz := by
  have h1 : Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_105 ≫ Scheme.Hom.stalkMap g z
      = Scheme.Hom.app g (g ''ᵁ U) ≫ T.presheaf.germ (g ⁻¹ᵁ (g ''ᵁ U)) z h_ne_zero_105 :=
    Scheme.Hom.germ_stalkMap g (g ''ᵁ U) z h_ne_zero_105
  rw [h1, ← Category.assoc]
  simp
  exact presheaf_map_eq_to_hom_germ _ z hz h_ne_zero_105

private theorem stalk_map_germ_apply {Y T : Scheme.{u}} (g : T ⟶ Y) [IsOpenImmersion g]
    (U : T.Opens) (z : ↥T) (hz : z ∈ U) (h_ne_zero_105 : g.base z ∈ (g ''ᵁ U : Y.Opens))
    (a : Γ(T, U)) :
    (ConcreteCategory.hom (Scheme.Hom.stalkMap g z))
        ((ConcreteCategory.hom (Y.presheaf.germ (g ''ᵁ U) (g.base z) h_ne_zero_105))
          ((ConcreteCategory.hom (Scheme.Hom.appIso g U).inv) a))
      = (ConcreteCategory.hom (T.presheaf.germ U z hz)) a := by
  have h := congrArg (fun m : Γ(T, U) ⟶ T.presheaf.stalk z => (ConcreteCategory.hom m) a)
    (open_immersion_app_iso_inv_germ g U z hz h_ne_zero_105)
  simpa only [CommRingCat.comp_apply] using h

theorem nonsmooth_locus_preimage_eq (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover_top_map i).base ⁻¹'
        (s.terminal_tower_map.base ⁻¹' ((nonsmooth_locus f : Closeds ↥X) : Set ↥X))
      = (d.seq i).terminal_tower_map.base ⁻¹'
        ((nonsmooth_locus (d.cover.f i ≫ f) : Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have hcomp := d.cover_top_map_commutes i
  have exists_bounded_automorphy_factor_1 := d.nonsmooth_locus_on_cover i
  ext x
  simp only [Set.mem_preimage]
  have hx : s.terminal_tower_map.base ((d.cover_top_map i).base x)
      = (d.cover.f i).base ((d.seq i).terminal_tower_map.base x) := by
    have h := congrArg (fun g : (d.seq i).top ⟶ X => g.base x) hcomp
    simpa using h
  rw [hx, ← Set.mem_preimage, exists_bounded_automorphy_factor_1]

theorem nonsmooth_ideal_preimage_eq (d : BlowupSequenceOpenCover k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (preimage_ideal_sheaf s.terminal_tower_map (nonsmooth_locus f)).comap (d.cover_top_map i)
      = preimage_ideal_sheaf (d.seq i).terminal_tower_map (nonsmooth_locus (d.cover.f i ≫ f)) := by
  have h1 := d.nonsmooth_locus_preimage_eq i
  unfold preimage_ideal_sheaf
  exact comap_vanishing_ideal (d.cover_top_map i) _ _ h1.symm

private theorem ideal_condition_of_local_comap {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (H : ∀ y : ↥Y, ∃ (T : Scheme.{u}) (g : T ⟶ Y) (_ : IsOpenImmersion g) (z : ↥T),
      g.base z = y ∧ ideal_sheaf_condition_2 (I.comap g)) : ideal_sheaf_condition_2 I := by
  intro y
  obtain ⟨T, g, hg, z, hzy, h_arg_12479⟩ := H y
  subst hzy
  have := hg
  obtain ⟨hreg, U, h_loc_11508, n, F, J, to_homogeneous_elimination_data, local_valuation_transfer_of_variable_family⟩ := h_arg_12479 z
  have : IsRegularLocalRing ↑(T.presheaf.stalk z) := hreg
  obtain ⟨E, hE⟩ : ∃ E : (↑(Y.presheaf.stalk (g.base z)) : Type u) ≃+* ↑(T.presheaf.stalk z),
      ∀ x, E x = (ConcreteCategory.hom (Scheme.Hom.stalkMap g z)) x :=
    ⟨(asIso (Scheme.Hom.stalkMap g z)).commRingCatIsoToRingEquiv, fun _ => rfl⟩
  have h_ne_zero_105 : g.base z ∈ (g ''ᵁ (U : T.Opens) : Y.Opens) := ⟨z, h_loc_11508, rfl⟩
  have h_loc_11180 : IsAffineOpen (g ''ᵁ (U : T.Opens)) :=
    (U.2 : IsAffineOpen (U : T.Opens)).image_of_isOpenImmersion g
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) :=
    surjective_iso_inv (Scheme.Hom.appIso g (U : T.Opens))
  refine ⟨IsRegularLocalRing.of_ringEquiv E.symm,
    ⟨g ''ᵁ (U : T.Opens), h_loc_11180⟩, h_ne_zero_105, n,
    fun i => (ConcreteCategory.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i), J, ?_, ?_⟩
  · refine local_coordinates_congr E.symm n _ _ ?_ to_homogeneous_elimination_data
    intro i
    have h_loc_18476 := stalk_map_germ_apply g (U : T.Opens) z h_loc_11508 h_ne_zero_105 (F i)
    rw [← hE] at h_loc_18476
    rw [← h_loc_18476, E.symm_apply_apply]
  · have h1 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I g U
    rw [local_valuation_transfer_of_variable_family] at h1
    have h2 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.span {∏ i ∈ J, F i})
        = Ideal.span {∏ i ∈ J,
            (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv) (F i)} := by
      rw [Ideal.map_span, Set.image_singleton, map_prod]
    have h3 : Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
        (Ideal.comap (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv)
          (I.ideal ⟨g ''ᵁ (U : T.Opens), h_loc_11180⟩))
        = I.ideal ⟨g ''ᵁ (U : T.Opens), h_loc_11180⟩ :=
      Ideal.map_comap_of_surjective _ hsurj _
    exact (h3.symm.trans
      (congrArg (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appIso g (U : T.Opens)).inv))
        h1.symm)).trans h2

theorem terminal_preimage_ideal_condition (d : BlowupSequenceOpenCover k f s) [LocallyOfFinitePresentation f] :
    ideal_sheaf_condition_2 (preimage_ideal_sheaf s.terminal_tower_map (nonsmooth_locus f)) := by
  refine ideal_condition_of_local_comap _ ?_
  intro y
  obtain ⟨i, z, hz⟩ := d.cover_top_jointly_surjective_1 y
  refine ⟨(d.seq i).top, d.cover_top_map i, inferInstance, z, hz, ?_⟩
  rw [d.nonsmooth_ideal_preimage_eq i]
  exact (d.morphism_compatibility i).2.2.2.2.2

end BlowupSequenceOpenCover

end SchemeGeometry_7
