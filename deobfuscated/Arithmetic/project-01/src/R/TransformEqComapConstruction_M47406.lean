import Mathlib
import R.SchemeResolutionProperty_M25534
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def ideal_open_on_subscheme {Y : Scheme.{u}} (F T : Y.IdealSheafData) : (T.subscheme).Opens :=
  T.subschemeι ⁻¹ᵁ F.support.compl

theorem subscheme_open_eq_preimage {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ((ideal_open_on_subscheme F T : (T.subscheme).Opens) : Set (T.subscheme)) =
      ⇑T.subschemeι.base ⁻¹' ((F.support.compl : Y.Opens) : Set Y) := rfl

def ideal_locus_morphism {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    (ideal_open_on_subscheme F T).toScheme ⟶ Y :=
  Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι

theorem ideal_locus_map_factorization {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    ideal_locus_morphism F T = Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι := rfl

def bounded_star_subalgebra {Y : Scheme.{u}} (F T : Y.IdealSheafData) : Y.IdealSheafData :=
  (ideal_locus_morphism F T).ker

theorem ideal_locus_kernel {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    bounded_star_subalgebra F T = (ideal_locus_morphism F T).ker := rfl

theorem ideal_subscheme_inclusion_eq {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ideal_subscheme_inclusion π Z D = ideal_locus_morphism (Z.comap π) (D.comap π) := rfl

theorem transform_eq_comap_construction {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    transform_ideal_sheaf π Z D = bounded_star_subalgebra (Z.comap π) (D.comap π) := rfl

private theorem ideal_locus_range {Y : Scheme.{u}} (F T : Y.IdealSheafData) :
    Set.range ⇑(ideal_locus_morphism F T) = (T.support : Set ↥Y) \ (F.support : Set ↥Y) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    have hp : Scheme.Opens.ι (ideal_open_on_subscheme F T) p ∈
        ((ideal_open_on_subscheme F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self p
    rw [subscheme_open_eq_preimage] at hp
    show T.subschemeι (Scheme.Opens.ι (ideal_open_on_subscheme F T) p) ∈
        (T.support : Set ↥Y) \ (F.support : Set ↥Y)
    refine ⟨?_, hp⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← Scheme.IdealSheafData.range_subschemeι] at hy1
    obtain ⟨q, rfl⟩ := hy1
    have hq : q ∈ ((ideal_open_on_subscheme F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [subscheme_open_eq_preimage]
      exact hy2
    rw [← Scheme.Opens.range_ι] at hq
    obtain ⟨p, hp⟩ := hq
    refine ⟨p, ?_⟩
    show T.subschemeι (Scheme.Opens.ι (ideal_open_on_subscheme F T) p) = T.subschemeι q
    rw [hp]

theorem quasi_compact_restricted_ideal_locus {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.Opens) :
    QuasiCompact (ideal_locus_morphism (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V)) := by
  constructor
  intro U hU hUc
  have hV := Scheme.Hom.isEmbedding (f := Scheme.Opens.ι V)
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι)
  have hg' := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (ideal_open_on_subscheme (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V)) ≫
      (restrict_ideal_sheaf T V).subschemeι)
  have h_loc_1802 : Set.range ⇑(ideal_locus_morphism (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V))
      = ⇑(Scheme.Opens.ι V) ⁻¹' ((T.support : Set ↥Y) \ (F.support : Set ↥Y)) := by
    rw [ideal_locus_range, restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, Set.preimage_sdiff]
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, SetLike.mem_coe,
      Scheme.IdealSheafData.mem_support_comap_of_mem_support]
  have hUo : IsOpen (⇑(Scheme.Opens.ι V) '' U) := by
    obtain ⟨W, hW, hWU⟩ := hV.toIsInducing.isOpen_iff.mp hU
    rw [← hWU, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact hW.inter V.isOpen
  have h_loc_10156 : IsCompact (⇑(Scheme.Opens.ι V) '' U) := hUc.image hV.continuous
  have h_loc_3471 : IsCompact (⇑(ideal_locus_morphism F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U)) :=
    QuasiCompact.isCompact_preimage _ hUo h_loc_10156
  have h_loc_2541 : IsCompact (⇑(ideal_locus_morphism F T) ''
      (⇑(ideal_locus_morphism F T) ⁻¹' (⇑(Scheme.Opens.ι V) '' U))) := h_loc_3471.image hg.continuous
  rw [Set.image_preimage_eq_inter_range, ideal_locus_range] at h_loc_2541
  have h2 : IsCompact (⇑(Scheme.Opens.ι V) '' (U ∩ ⇑(Scheme.Opens.ι V) ⁻¹'
      ((T.support : Set ↥Y) \ (F.support : Set ↥Y)))) := by
    rw [Set.image_inter_preimage]
    exact h_loc_2541
  have h3 := hV.toIsInducing.isCompact_iff.mpr h2
  have h_le_4222 : IsCompact (⇑(ideal_locus_morphism (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V)) ''
      (⇑(ideal_locus_morphism (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V)) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, h_loc_1802]
    exact h3
  exact hg'.toIsInducing.isCompact_iff.mpr h_le_4222

private theorem is_compact_subset_affine_open {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {U : Y.Opens} (hU : IsAffineOpen U) {S : Set ↥Y} (hS : S ⊆ (U : Set ↥Y)) :
    IsCompact S := by
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : NoetherianSpace ↥U := noetherianSpace_of_isAffineOpen U hU
  have h1 : IsCompact ((Subtype.val : ↥U → ↥Y) ⁻¹' S) := NoetherianSpace.isCompact _
  have h2 := h1.image continuous_subtype_val
  have hsub : S ⊆ Set.range (Subtype.val : ↥U → ↥Y) := fun x hx => ⟨⟨x, hS hx⟩, rfl⟩
  rwa [Set.image_preimage_eq_of_subset hsub] at h2

private theorem exists_noetherian_neighborhood {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (y : ↥Y) :
    ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S ⊆ V, IsCompact S := by
  have h : (⨆ i : Y.affineOpens, (i : Y.Opens)) = ⊤ := iSup_affineOpens_eq_top Y
  have hy : y ∈ (⨆ i : Y.affineOpens, (i : Y.Opens)) := by
    rw [h]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨((i : Y.Opens) : Set ↥Y), (i : Y.Opens).isOpen, hi,
    fun S hS => is_compact_subset_affine_open i.2 hS⟩

private theorem is_compact_subset_of_locally_noetherian {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {K S : Set ↥Y} (hK : IsCompact K) (hS : S ⊆ K) : IsCompact S := by
  have key : ∀ y : ↥Y, ∃ V : Set ↥Y, IsOpen V ∧ y ∈ V ∧ ∀ S' ⊆ V, IsCompact S' :=
    fun y => exists_noetherian_neighborhood y
  choose V hVopen h_loc_14041 hVcomp using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hVopen
    (fun y _ => Set.mem_iUnion.2 ⟨y, h_loc_14041 y⟩)
  have h_loc_5482 : S = ⋃ y ∈ (t : Set ↥Y), (S ∩ V y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (hS hx))
      exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.2 hy, hx, hxy⟩
    · obtain ⟨y, -, hx1, -⟩ := Set.mem_iUnion₂.1 hx
      exact hx1
  rw [h_loc_5482]
  exact t.finite_toSet.isCompact_biUnion fun y _ => hVcomp y _ Set.inter_subset_right

theorem ideal_locus_quasi_compact {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (F T : Y.IdealSheafData) :
    QuasiCompact (ideal_locus_morphism F T) := by
  constructor
  intro U _ hUc
  have hg := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι)
  have h_le_4222 : IsCompact (⇑(ideal_locus_morphism F T) '' (⇑(ideal_locus_morphism F T) ⁻¹' U)) := by
    rw [Set.image_preimage_eq_inter_range, ideal_locus_range]
    exact is_compact_subset_of_locally_noetherian hUc Set.inter_subset_left
  exact hg.toIsInducing.isCompact_iff.mpr h_le_4222

theorem quasi_compact_ideal_locus {Y : Scheme.{u}}
    [NoetherianSpace Y] (F T : Y.IdealSheafData) :
    QuasiCompact (ideal_locus_morphism F T) := by
  have h_loc_6245 := Scheme.Hom.isEmbedding
    (f := Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι)
  have : NoetherianSpace ((ideal_open_on_subscheme F T).toScheme) :=
    h_loc_6245.toIsInducing.noetherianSpace
  exact ⟨fun U _ _ => NoetherianSpace.isCompact _⟩

private theorem ideal_comap_id {R : CommRingCat.{u}} (I : Ideal R) :
    Ideal.comap (CommRingCat.Hom.hom (𝟙 R)) I = I := by
  ext x
  simp only [Ideal.mem_comap, CommRingCat.hom_id, RingHom.id_apply]

private theorem ker_comp_reindex {A : Scheme.{u}} {R : CommRingCat.{u}}
    {P Q : A.Opens} (e : P = Q) (φ : R ⟶ A.presheaf.obj (Opposite.op Q)) :
    RingHom.ker (CommRingCat.Hom.hom (φ ≫ A.presheaf.map (eqToHom e).op))
      = RingHom.ker φ.hom := by
  subst e
  simp

private theorem ker_comap_open {A B : Scheme.{u}} (m : A ⟶ B) [QuasiCompact m]
    (V : B.Opens) : m.ker.comap V.ι = (m ∣_ V).ker := by
  have : QuasiCompact (m ∣_ V) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Hom.ker_apply,
    Scheme.Hom.ker_apply, morphismRestrict_app]
  refine Eq.trans ?_ (ker_comp_reindex _ _).symm
  simp
  exact ideal_comap_id _

private theorem quasi_compact_of_eq {A C : Scheme.{u}} {f g : A ⟶ C} (h : f = g)
    (hf : QuasiCompact g) : QuasiCompact f := by
  subst h
  exact hf

private theorem ker_le_ker_comp_1 {A B C : Scheme.{u}} (a : A ⟶ B) (m : B ⟶ C)
    [QuasiCompact m] [QuasiCompact (a ≫ m)] : m.ker ≤ (a ≫ m).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have key : ((a ≫ m).app U.1).hom x = (a.app (m ⁻¹ᵁ U.1)).hom ((m.app U.1).hom x) :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ) x) (Scheme.Hom.comp_app a m U.1)
  refine RingHom.mem_ker.mpr ?_
  rw [key, hx]
  exact map_zero _

private theorem ker_eq_of_mutual_factorization {A B C : Scheme.{u}} (u : A ⟶ C) (v : B ⟶ C)
    (hu : QuasiCompact u) (wed_100 : QuasiCompact v) (a : A ⟶ B) (b : B ⟶ A)
    (ha : a ≫ v = u) (hb : b ≫ u = v) : u.ker = v.ker := by
  have := hu
  have := wed_100
  have h1 : QuasiCompact (a ≫ v) := quasi_compact_of_eq ha hu
  have h2 : QuasiCompact (b ≫ u) := quasi_compact_of_eq hb wed_100
  refine le_antisymm ?_ ?_
  · rw [← hb]
    exact ker_le_ker_comp_1 b u
  · rw [← ha]
    exact ker_le_ker_comp_1 a v

private theorem scheme_hom_congr_apply {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) (x : ↥A) :
    φ x = ψ x := by rw [h]

private theorem mem_subscheme_open_iff {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    (z : ↥(T.subscheme)) :
    z ∈ ((ideal_open_on_subscheme F T : (T.subscheme).Opens) : Set ↥(T.subscheme))
      ↔ T.subschemeι z ∉ ((F.support : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  rw [subscheme_open_eq_preimage]
  exact Iff.rfl

private theorem subscheme_restriction_comparison_maps {Y : Scheme.{u}} (T : Y.IdealSheafData)
    (V : Y.Opens) :
    (∃ p : ((T.comap V.ι).subscheme) ⟶ (T.subschemeι ⁻¹ᵁ V).toScheme,
        p ≫ (T.subschemeι ∣_ V) = (T.comap V.ι).subschemeι) ∧
      (∃ q : (T.subschemeι ⁻¹ᵁ V).toScheme ⟶ ((T.comap V.ι).subscheme),
        q ≫ (T.comap V.ι).subschemeι = T.subschemeι ∣_ V) := by
  have : IsClosedImmersion (T.subschemeι ∣_ V) := inferInstance
  have exists_det_difference_representation : (T.subschemeι ∣_ V).ker = ((T.comap V.ι).subschemeι).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← ker_comap_open,
      Scheme.IdealSheafData.ker_subschemeι]
  refine ⟨⟨IsClosedImmersion.lift (T.subschemeι ∣_ V) ((T.comap V.ι).subschemeι) exists_det_difference_representation.le,
      by simp⟩,
    ⟨IsClosedImmersion.lift ((T.comap V.ι).subschemeι) (T.subschemeι ∣_ V) exists_det_difference_representation.ge, by simp⟩⟩

private theorem restrict_ideal_locus {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ a : (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
        (ideal_locus_morphism F T ⁻¹ᵁ V).toScheme,
      a ≫ (ideal_locus_morphism F T ∣_ V) = ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) := by
  obtain ⟨⟨p, hp⟩, -⟩ := subscheme_restriction_comparison_maps T V
  have h_loc_24193 : (Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) ≫ T.subschemeι
      = ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι T.subschemeι V,
      ← Category.assoc p, hp, ideal_locus_map_factorization (F.comap V.ι) (T.comap V.ι), Category.assoc]
  have h_loc_23673 : Set.range ⇑(Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      ⊆ Set.range ⇑(Scheme.Opens.ι (ideal_open_on_subscheme F T)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, mem_subscheme_open_iff]
    have hx : Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) x
        ∈ ((ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι) :
            ((T.comap V.ι).subscheme).Opens) : Set ↥((T.comap V.ι).subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : T.subschemeι
          ((Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) x)
        = V.ι (ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) x) := scheme_hom_congr_apply h_loc_24193 x
    rw [key]
    intro hcon
    refine (mem_subscheme_open_iff (F.comap V.ι) (T.comap V.ι) _).mp hx ?_
    rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_comap_of_mem_support]
    exact SetLike.mem_coe.mp hcon
  obtain ⟨c, hc⟩ : ∃ c : (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (ideal_open_on_subscheme F T).toScheme,
      c ≫ Scheme.Opens.ι (ideal_open_on_subscheme F T)
        = Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
            Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (ideal_open_on_subscheme F T))
      (Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) ≫ p ≫
        Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) h_loc_23673, by simp⟩
  have hc' : c ≫ ideal_locus_morphism F T
      = ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
    have h0 : (c ≫ Scheme.Opens.ι (ideal_open_on_subscheme F T)) ≫ T.subschemeι
        = ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) ≫ V.ι := by
      rw [hc]
      exact h_loc_24193
    rw [ideal_locus_map_factorization F T, ← Category.assoc]
    exact h0
  have h_loc_6643 : Set.range ⇑c
      ⊆ Set.range ⇑(Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V)) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show ideal_locus_morphism F T (c x) ∈ ((V : Y.Opens) : Set ↥Y)
    have key : ideal_locus_morphism F T (c x)
        = V.ι (ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) x) := scheme_hom_congr_apply hc' x
    rw [key, ← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨a, ha⟩ : ∃ a : (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)).toScheme ⟶
      (ideal_locus_morphism F T ⁻¹ᵁ V).toScheme,
      a ≫ Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) = c :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V)) c h_loc_6643, by simp⟩
  refine ⟨a, ?_⟩
  rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, ha]
  exact hc'

private theorem ideal_locus_comap_open {Y : Scheme.{u}}
    (F T : Y.IdealSheafData) (V : Y.Opens) :
    ∃ b : (ideal_locus_morphism F T ⁻¹ᵁ V).toScheme ⟶
        (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ ideal_locus_morphism (F.comap V.ι) (T.comap V.ι) = ideal_locus_morphism F T ∣_ V := by
  obtain ⟨-, ⟨q, hq⟩⟩ := subscheme_restriction_comparison_maps T V
  have h_loc_8914 : Set.range ⇑(Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (ideal_open_on_subscheme F T))
      ⊆ Set.range ⇑(Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hy : Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) y
        ∈ ((ideal_locus_morphism F T ⁻¹ᵁ V : ((ideal_open_on_subscheme F T).toScheme).Opens) :
            Set ↥((ideal_open_on_subscheme F T).toScheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    exact hy
  obtain ⟨w, hw⟩ : ∃ w : (ideal_locus_morphism F T ⁻¹ᵁ V).toScheme ⟶
      (T.subschemeι ⁻¹ᵁ V).toScheme,
      w ≫ Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V)
        = Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) ≫
            Scheme.Opens.ι (ideal_open_on_subscheme F T) :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V))
      (Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) ≫
        Scheme.Opens.ι (ideal_open_on_subscheme F T)) h_loc_8914, by simp⟩
  have h_loc_4713 : Set.range ⇑(w ≫ q)
      ⊆ Set.range ⇑(Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι))) := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, mem_subscheme_open_iff, SetLike.mem_coe,
      Scheme.IdealSheafData.mem_support_comap_of_mem_support]
    have hy : Scheme.Opens.ι (ideal_open_on_subscheme F T)
          (Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) y)
        ∈ ((ideal_open_on_subscheme F T : (T.subscheme).Opens) : Set ↥(T.subscheme)) := by
      rw [← Scheme.Opens.range_ι]
      exact Set.mem_range_self _
    have key : V.ι ((T.comap V.ι).subschemeι ((w ≫ q) y))
        = T.subschemeι (Scheme.Opens.ι (ideal_open_on_subscheme F T)
            (Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) y)) := by
      have e1 : (T.comap V.ι).subschemeι ((w ≫ q) y) = (T.subschemeι ∣_ V) (w y) :=
        scheme_hom_congr_apply hq (w y)
      have e2 : V.ι ((T.subschemeι ∣_ V) (w y))
          = T.subschemeι (Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)) :=
        scheme_hom_congr_apply (morphismRestrict_ι T.subschemeι V) (w y)
      have spe_100 : Scheme.Opens.ι (T.subschemeι ⁻¹ᵁ V) (w y)
          = Scheme.Opens.ι (ideal_open_on_subscheme F T)
              (Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) y) :=
        scheme_hom_congr_apply hw y
      rw [e1, e2, spe_100]
    rw [key]
    exact (mem_subscheme_open_iff F T _).mp hy
  obtain ⟨b, analytic_polynomial_condition_of_special_linear⟩ : ∃ b : (ideal_locus_morphism F T ⁻¹ᵁ V).toScheme ⟶
      (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)).toScheme,
      b ≫ Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)) = w ≫ q :=
    ⟨IsOpenImmersion.lift (Scheme.Opens.ι (ideal_open_on_subscheme (F.comap V.ι) (T.comap V.ι)))
      (w ≫ q) h_loc_4713, by simp⟩
  have hb' : (w ≫ q) ≫ ((T.comap V.ι).subschemeι ≫ V.ι)
      = Scheme.Opens.ι (ideal_locus_morphism F T ⁻¹ᵁ V) ≫
          (Scheme.Opens.ι (ideal_open_on_subscheme F T) ≫ T.subschemeι) := by
    rw [Category.assoc, ← Category.assoc q, hq, morphismRestrict_ι, ← Category.assoc w, hw,
      Category.assoc]
  refine ⟨b, ?_⟩
  rw [← cancel_mono V.ι, ideal_locus_map_factorization (F.comap V.ι) (T.comap V.ι),
    ← Category.assoc b, analytic_polynomial_condition_of_special_linear, Category.assoc, morphismRestrict_ι]
  exact hb'

theorem restrict_residual_ideal {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.Opens) :
    restrict_ideal_sheaf (bounded_star_subalgebra F T) V = bounded_star_subalgebra (restrict_ideal_sheaf F V) (restrict_ideal_sheaf T V) := by
  have h_loc_18459 := quasi_compact_restricted_ideal_locus F T V
  rw [restrict_ideal_sheaf_eq_comap_1, ideal_locus_kernel, ker_comap_open, ideal_locus_kernel]
  obtain ⟨a, ha⟩ := restrict_ideal_locus F T V
  obtain ⟨b, hb⟩ := ideal_locus_comap_open F T V
  exact ker_eq_of_mutual_factorization _ _ inferInstance h_loc_18459 b a hb ha

private theorem mem_basic_open_iff_not_mem_prime_2 {Y : Scheme.{u}} (V : Y.affineOpens)
    (t : Γ(Y, V.1)) {x : ↥Y} (hx : x ∈ V.1) :
    x ∈ Y.basicOpen t ↔ t ∉ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) = x := V.2.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (V.2.primeIdealOf ⟨x, hx⟩) ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen t ↔ x ∈ Y.basicOpen t := by
    constructor
    · intro h
      rw [← h1]
      exact h
    · intro h
      show V.2.fromSpec.base (V.2.primeIdealOf ⟨x, hx⟩) ∈ Y.basicOpen t
      rw [h1]
      exact h
  rw [← h2, V.2.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen t _

private theorem support_compl_inf_eq_basic_open {Y : Scheme.{u}} (F : Y.IdealSheafData)
    (V : Y.affineOpens) (t : Γ(Y, V.1)) (ht : F.ideal V = Ideal.span {t}) :
    F.support.compl ⊓ V.1 = Y.basicOpen t := by
  have key : ∀ (x : ↥Y), x ∈ V.1 → (x ∈ F.support ↔ x ∉ Y.basicOpen t) := by
    intro x hx
    rw [F.mem_support_iff_of_mem hx, ht, Scheme.zeroLocus_span, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (Y.basicOpen_le t))
  · have hx1 : x ∈ F.support.compl := hx.1
    have hx2 : x ∈ V.1 := hx.2
    by_contra hb
    exact hx1 ((key x hx2).mpr hb)
  · exact fun hs => ((key x (Y.basicOpen_le t hx)).mp hs) hx

private theorem image_preimage_open_le {S : Scheme.{u}} (W V' : S.Opens) :
    Scheme.Opens.ι W ''ᵁ (Scheme.Opens.ι W ⁻¹ᵁ V') ≤ V' := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_le_right

private theorem restrict_eq_zero_iff_1 {S : Scheme.{u}} {A B P : S.Opens} (e : A = B) (hA : A ≤ P)
    (hB : B ≤ P) (z : Γ(S, P)) :
    ((S.presheaf.map (homOfLE hA).op).hom z = 0) ↔
      ((S.presheaf.map (homOfLE hB).op).hom z = 0) := by
  subst e
  rfl

private theorem restrict_basic_open_eq_zero_iff {S : Scheme.{u}} {P : S.Opens} (hP : IsAffineOpen P)
    (s y : Γ(S, P)) :
    (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom y = 0 ↔ ∃ n : ℕ, s ^ n * y = 0 := by
  have := hP.isLocalization_basicOpen s
  have halg : ∀ z : Γ(S, P), algebraMap Γ(S, P) Γ(S, S.basicOpen s) z
      = (S.presheaf.map (homOfLE (S.basicOpen_le s)).op).hom z := fun _ => rfl
  rw [← halg y]
  constructor
  · intro hy
    have h0 : algebraMap Γ(S, P) Γ(S, S.basicOpen s) y
        = algebraMap Γ(S, P) Γ(S, S.basicOpen s) 0 := by
      rw [map_zero]
      exact hy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers s)
      Γ(S, S.basicOpen s)).mp h0
    obtain ⟨n, hn⟩ := c.2
    refine ⟨n, ?_⟩
    rw [mul_zero] at hc
    rw [← hn] at hc
    exact hc
  · rintro ⟨n, hn⟩
    have hu : IsUnit (algebraMap Γ(S, P) Γ(S, S.basicOpen s) s) :=
      IsLocalization.map_units (M := Submonoid.powers s) Γ(S, S.basicOpen s)
        ⟨s, Submonoid.mem_powers s⟩
    have h2 := congrArg (algebraMap Γ(S, P) Γ(S, S.basicOpen s)) hn
    rw [map_mul, map_pow, map_zero] at h2
    obtain ⟨v, wed_100⟩ := hu.pow n
    have h4 : (v : Γ(S, S.basicOpen s)) * algebraMap Γ(S, P) Γ(S, S.basicOpen s) y = 0 := by
      rw [wed_100]
      exact h2
    have h5 := congrArg
      (fun z => ((v⁻¹ : (Γ(S, S.basicOpen s))ˣ) : Γ(S, S.basicOpen s)) * z) h4
    simpa using h5

private theorem ker_subscheme_app_1 {Y : Scheme.{u}} (T : Y.IdealSheafData) (U : Y.affineOpens) :
    RingHom.ker ((T.subschemeι.app U.1)).hom = T.ideal U := by
  have : QuasiCompact T.subschemeι := inferInstance
  rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι]

theorem mem_saturation_iff_exists_pow_mul {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (f : Γ(Y, V.1)) :
    f ∈ (bounded_star_subalgebra F T).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
  have h_loc_25050 : IsAffineOpen (T.subschemeι ⁻¹ᵁ V.1) := V.2.preimage T.subschemeι
  have h_loc_14542 : Scheme.Opens.ι (ideal_open_on_subscheme F T) ''ᵁ
        (Scheme.Opens.ι (ideal_open_on_subscheme F T) ⁻¹ᵁ (T.subschemeι ⁻¹ᵁ V.1)) =
      T.subscheme.basicOpen ((T.subschemeι.app V.1).hom t) := by
    have h1 : (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1)
        = T.subschemeι ⁻¹ᵁ (F.support.compl ⊓ V.1) := rfl
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    show (T.subschemeι ⁻¹ᵁ F.support.compl) ⊓ (T.subschemeι ⁻¹ᵁ V.1) = _
    rw [h1, support_compl_inf_eq_basic_open F V t ht, Scheme.preimage_basicOpen]
  have h_loc_24305 : ∀ z : Γ(T.subscheme, T.subschemeι ⁻¹ᵁ V.1),
      ((Scheme.Opens.ι (ideal_open_on_subscheme F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z = 0 ↔
      (T.subscheme.presheaf.map (homOfLE
        (T.subscheme.basicOpen_le ((T.subschemeι.app V.1).hom t))).op).hom z = 0 := by
    intro z
    have e1 : ((Scheme.Opens.ι (ideal_open_on_subscheme F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom z
        = (T.subscheme.presheaf.map (homOfLE
            (image_preimage_open_le (ideal_open_on_subscheme F T) (T.subschemeι ⁻¹ᵁ V.1))).op).hom z := rfl
    rw [e1]
    exact restrict_eq_zero_iff_1 h_loc_14542 _ _ z
  have hS : f ∈ (bounded_star_subalgebra F T).ideal V ↔ ((ideal_locus_morphism F T).app V.1).hom f = 0 := by
    rw [ideal_locus_kernel, Scheme.Hom.ker_apply]
    exact RingHom.mem_ker
  have hT : ∀ a : Γ(Y, V.1), a ∈ T.ideal V ↔ (T.subschemeι.app V.1).hom a = 0 := by
    intro a
    rw [← ker_subscheme_app_1 T V]
    exact RingHom.mem_ker
  have hmul : ∀ (n : ℕ) (a : Γ(Y, V.1)),
      (T.subschemeι.app V.1).hom (t ^ n * a)
        = ((T.subschemeι.app V.1).hom t) ^ n * ((T.subschemeι.app V.1).hom a) := by
    intro n a
    rw [map_mul, map_pow]
  have main : ((Scheme.Opens.ι (ideal_open_on_subscheme F T)).app (T.subschemeι ⁻¹ᵁ V.1)).hom
      ((T.subschemeι.app V.1).hom f) = 0 ↔ ∃ n : ℕ, t ^ n * f ∈ T.ideal V := by
    rw [h_loc_24305 ((T.subschemeι.app V.1).hom f),
      restrict_basic_open_eq_zero_iff h_loc_25050 ((T.subschemeι.app V.1).hom t)
        ((T.subschemeι.app V.1).hom f)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, (hT _).mpr ?_⟩
      rw [hmul]
      exact hn
    · rintro ⟨n, hn⟩
      have h := (hT _).mp hn
      rw [hmul] at h
      exact ⟨n, h⟩
  exact hS.trans main

theorem transform_of_principal_factor {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (J : Ideal Γ(Y, V.1))
    (h_loc_17646 : T.ideal V = Ideal.span {t} * J)
    (blo_104 : ∀ g : Γ(Y, V.1), t * g ∈ J → g ∈ J) :
    (bounded_star_subalgebra F T).ideal V = J := by
  have hsub : Ideal.span {t} * J ≤ J :=
    Ideal.mul_le.2 (fun r _ s hs => J.mul_mem_left r hs)
  have h_loc_3218 : ∀ (n : ℕ) (g : Γ(Y, V.1)), t ^ n * g ∈ J → g ∈ J := by
    intro n
    induction n with
    | zero =>
        intro g hg
        simpa using hg
    | succ m ih =>
        intro g hg
        refine blo_104 g (ih (t * g) ?_)
        have hrw : t ^ m * (t * g) = t ^ (m + 1) * g := by ring
        rw [hrw]
        exact hg
  ext f
  rw [mem_saturation_iff_exists_pow_mul F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    rw [h_loc_17646] at hn
    exact h_loc_3218 n f (hsub hn)
  · intro hf
    refine ⟨1, ?_⟩
    rw [h_loc_17646, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self t) hf

theorem transform_eq_top_of_power_mem {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ T.ideal V) :
    (bounded_star_subalgebra F T).ideal V = ⊤ := by
  have htm : t ^ m ∈ T.ideal V := hm (Ideal.mem_span_singleton_self _)
  rw [Ideal.eq_top_iff_one, mem_saturation_iff_exists_pow_mul F T V t ht 1]
  exact ⟨m, by simpa using htm⟩

theorem bounded_subalgebra_ideal_of_unit {Y : Scheme.{u}} (F T : Y.IdealSheafData)
    [QuasiCompact (ideal_locus_morphism F T)] (V : Y.affineOpens) (t : Γ(Y, V.1))
    (ht : F.ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (bounded_star_subalgebra F T).ideal V = T.ideal V := by
  ext f
  rw [mem_saturation_iff_exists_pow_mul F T V t ht f]
  constructor
  · rintro ⟨n, hn⟩
    exact ((T.ideal V).unit_mul_mem_iff_mem (hu.pow n)).mp hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

theorem transform_congr_of_comap {X X' X₁ : Scheme.{u}} (π : X₁ ⟶ X) (π' : X₁ ⟶ X')
    (Z D : X.IdealSheafData) (Z' D' : X'.IdealSheafData)
    (int_109 : Z.comap π = Z'.comap π') (hD : D.comap π = D'.comap π') :
    transform_ideal_sheaf π Z D = transform_ideal_sheaf π' Z' D' := by
  rw [transform_eq_comap_construction π Z D, transform_eq_comap_construction π' Z' D', int_109, hD]

theorem transform_comp_open {X V' : Scheme.{u}} (U : X.Opens) (g : V' ⟶ U.toScheme)
    (Z D : X.IdealSheafData) :
    transform_ideal_sheaf (g ≫ U.ι) Z D = transform_ideal_sheaf g (restrict_ideal_sheaf Z U) (restrict_ideal_sheaf D U) := by
  refine transform_congr_of_comap (g ≫ U.ι) g Z D (restrict_ideal_sheaf Z U)
    (restrict_ideal_sheaf D U) ?_ ?_
  · simp [restrict_ideal_sheaf_eq_comap_1, Scheme.IdealSheafData.comap_comp]
  · simp [restrict_ideal_sheaf_eq_comap_1, Scheme.IdealSheafData.comap_comp]

theorem restrict_transform_ideal_sheaf {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z D)] (V : X₁.Opens) :
    restrict_ideal_sheaf (transform_ideal_sheaf π Z D) V = transform_ideal_sheaf (V.ι ≫ π) Z D := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  rw [transform_eq_comap_construction π Z D, transform_eq_comap_construction (V.ι ≫ π) Z D,
    restrict_residual_ideal (Z.comap π) (D.comap π) V, restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem quasi_compact_ideal_locus_congr {Y : Scheme.{u}}
    {F F' T T' : Y.IdealSheafData} (hF : F = F') (hT : T = T')
    (h : QuasiCompact (ideal_locus_morphism F T)) :
    QuasiCompact (ideal_locus_morphism F' T') := by
  subst hF
  subst hT
  exact h

theorem quasi_compact_subscheme_inclusion_restrict {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)] (V : X₁.Opens) :
    QuasiCompact (ideal_subscheme_inclusion (V.ι ≫ π) Z D) := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  have h2 : QuasiCompact (ideal_locus_morphism (restrict_ideal_sheaf (Z.comap π) V)
      (restrict_ideal_sheaf (D.comap π) V)) :=
    quasi_compact_restricted_ideal_locus (Z.comap π) (D.comap π) V
  have int_109 : restrict_ideal_sheaf (Z.comap π) V = Z.comap (V.ι ≫ π) := by
    rw [restrict_ideal_sheaf_eq_comap_1, Scheme.IdealSheafData.comap_comp]
  have hD : restrict_ideal_sheaf (D.comap π) V = D.comap (V.ι ≫ π) := by
    rw [restrict_ideal_sheaf_eq_comap_1, Scheme.IdealSheafData.comap_comp]
  show QuasiCompact (ideal_locus_morphism (Z.comap (V.ι ≫ π)) (D.comap (V.ι ≫ π)))
  exact quasi_compact_ideal_locus_congr int_109 hD h2

theorem mem_transform_ideal {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData)
    [QuasiCompact (ideal_subscheme_inclusion π Z D)] (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1)) :
    f ∈ (transform_ideal_sheaf π Z D).ideal V ↔ ∃ n : ℕ, t ^ n * f ∈ (D.comap π).ideal V := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  rw [transform_eq_comap_construction π Z D]
  exact mem_saturation_iff_exists_pow_mul (Z.comap π) (D.comap π) V t ht f

theorem transform_ideal_of_unit {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (hu : IsUnit t) :
    (transform_ideal_sheaf π Z D).ideal V = (D.comap π).ideal V := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  rw [transform_eq_comap_construction π Z D]
  exact bounded_subalgebra_ideal_of_unit (Z.comap π) (D.comap π) V t ht hu

theorem exceptional_generator_ideal_le {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (J : Ideal Γ(X₁, V.1))
    (h_le_6014 : (D.comap π).ideal V = Ideal.span {t} * J)
    (blo_104 : ∀ g : Γ(X₁, V.1), t * g ∈ J → g ∈ J) :
    (transform_ideal_sheaf π Z D).ideal V = J := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  rw [transform_eq_comap_construction π Z D]
  exact transform_of_principal_factor (Z.comap π) (D.comap π) V t ht J h_le_6014 blo_104

theorem exceptional_generator_power_mem {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (ideal_subscheme_inclusion π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (m : ℕ)
    (hm : Ideal.span {t ^ m} ≤ (D.comap π).ideal V) :
    (transform_ideal_sheaf π Z D).ideal V = ⊤ := by
  have hqc : QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π)) :=
    (inferInstance : QuasiCompact (ideal_subscheme_inclusion π Z D))
  rw [transform_eq_comap_construction π Z D]
  exact transform_eq_top_of_power_mem (Z.comap π) (D.comap π) V t ht m hm

theorem quasi_compact_subscheme_inclusion {X X₁ : Scheme.{u}}
    [NoetherianSpace X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    QuasiCompact (ideal_subscheme_inclusion π Z D) := by
  show QuasiCompact (ideal_locus_morphism (Z.comap π) (D.comap π))
  exact quasi_compact_ideal_locus (Z.comap π) (D.comap π)

end SchemeGeometry_7
