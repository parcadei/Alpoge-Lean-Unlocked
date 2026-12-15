import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.QuasiCompactIdealInclusion_M43716
import R.RestrictCoordinateIdeal_M86799
import R.EtaleCoordinateChart_M97060
import R.MemSupportComapOfMemSupport_M17658
import R.ExistsAffineOpenNeighborhood_M21671
import R.MapComapClosedImmersion_M18840
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry_1

namespace FiniteLocalIdeals

variable {T : SchemeOverField.{u}}

abbrev local_sq_error_cutoff_estimate (D : FiniteLocalIdeals T) (i : D.idx) : Scheme.{u} := (D.domains_open i).toScheme

abbrev local_morphism (D : FiniteLocalIdeals T) (i : D.idx) : D.local_sq_error_cutoff_estimate i ⟶ D.lie_word_functional_of_graph_condition :=
  Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i

theorem local_morphism_open_immersion (D : FiniteLocalIdeals T) (i : D.idx) :
    IsOpenImmersion (D.local_morphism i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i)
  infer_instance

instance open_immersion_local_morphism (D : FiniteLocalIdeals T) (i : D.idx) :
    IsOpenImmersion (D.local_morphism i) :=
  local_morphism_open_immersion D i

theorem closed_immersion_local_morphism (D : FiniteLocalIdeals T) (i : D.idx) :
    IsClosedImmersion (D.local_morphism i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i)
  infer_instance

instance closed_immersion_local_morphism_1 (D : FiniteLocalIdeals T) (i : D.idx) :
    IsClosedImmersion (D.local_morphism i) :=
  closed_immersion_local_morphism D i

theorem quasi_compact_local_morphism_1 (D : FiniteLocalIdeals T) (i : D.idx) :
    QuasiCompact (D.local_morphism i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i)
  infer_instance

instance quasi_compact_local_morphism (D : FiniteLocalIdeals T) (i : D.idx) :
    QuasiCompact (D.local_morphism i) :=
  quasi_compact_local_morphism_1 D i

theorem local_morphism_comp_projection (D : FiniteLocalIdeals T) (i : D.idx) :
    D.local_morphism i ≫ D.local_ideals_projection = (D.domains_open i).ι := by
  exact coproduct_inclusion_comp_open_family T.scheme D.domains_open i

theorem local_morphism_projection_assoc (D : FiniteLocalIdeals T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.local_morphism i ≫ D.local_ideals_projection ≫ h = (D.domains_open i).ι ≫ h := by
  exact sigma_inclusion_open_family_comp T.scheme D.domains_open i h

theorem local_projection_mem_domain (D : FiniteLocalIdeals T) (i : D.idx) (y : D.local_sq_error_cutoff_estimate i) :
    D.local_ideals_projection.base ((D.local_morphism i).base y) ∈ D.domains_open i := by
  have hmem : D.local_ideals_projection.base ((D.local_morphism i).base y) ∈ Set.range (D.domains_open i).ι.base := by
    rw [← local_morphism_comp_projection D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem binary_coordinate_ideal_comap (D : FiniteLocalIdeals T) (i : D.idx) :
    (ideal_sheaf_image_1 (D.local_morphism i) (D.binary_coordinate_ideal i)).comap (D.local_morphism i) = D.binary_coordinate_ideal i :=
  SchemeGeometry_7.comap_kernel_open_immersion (D.binary_coordinate_ideal i) (D.local_morphism i)

private theorem ideal_sheaf_image_eq_kernel_1 {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : ideal_sheaf_image_1 f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem subsingleton_sections_empty_open (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem kernel_ideal_eq_top_of_disjoint {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact subsingleton_sections_empty_open Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem local_image_ideal_eq_top_off_component (D : FiniteLocalIdeals T) {i j : D.idx} (hij : j ≠ i)
    (W : D.lie_word_functional_of_graph_condition.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.lie_word_functional_of_graph_condition), y ∈ Set.range (D.local_morphism i).base) :
    (ideal_sheaf_image_1 (D.local_morphism j) (D.binary_coordinate_ideal j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [ideal_sheaf_image_eq_kernel_1]
  refine kernel_ideal_eq_top_of_disjoint ((D.binary_coordinate_ideal j).subschemeι ≫ D.local_morphism j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, wed_100⟩ := hsub _ hz
  have hcomp : ((D.binary_coordinate_ideal j).subschemeι ≫ D.local_morphism j).base z
      = (D.local_morphism j).base ((D.binary_coordinate_ideal j).subschemeι.base z) := rfl
  exact sigma_inclusions_ne (fun t : D.idx => (D.domains_open t).toScheme) hij
    ((D.binary_coordinate_ideal j).subschemeι.base z) v (hcomp.symm.trans wed_100.symm)

theorem comap_local_ideal_sheaf (D : FiniteLocalIdeals T) (i : D.idx) :
    D.local_ideal_sheaf.comap (D.local_morphism i) = D.binary_coordinate_ideal i := by
  have h_loc_1676 : D.local_ideal_sheaf
      = ⨅ j : D.idx, ideal_sheaf_image_1 (D.local_morphism j) (D.binary_coordinate_ideal j) := rfl
  refine le_antisymm ?_ ?_
  · rw [h_loc_1676]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.local_morphism i) (iInf_le _ i))
      (le_of_eq (binary_coordinate_ideal_comap D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.local_morphism i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.local_morphism i)
    have hle : V.1 ≤ (D.local_morphism i) ⁻¹ᵁ ((D.local_morphism i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.local_morphism i) ''ᵁ V.1) : D.lie_word_functional_of_graph_condition.Opens) : Set ↥D.lie_word_functional_of_graph_condition),
        y ∈ Set.range (D.local_morphism i).base := by
      rintro y ⟨v, wed_100, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_ideal_affine D.local_ideal_sheaf (D.local_morphism i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_ideal_affine
      (ideal_sheaf_image_1 (D.local_morphism i) (D.binary_coordinate_ideal i)) (D.local_morphism i) ⟨_, hW⟩ V hle
    have h3 : D.local_ideal_sheaf.ideal ⟨_, hW⟩
        = (ideal_sheaf_image_1 (D.local_morphism i) (D.binary_coordinate_ideal i)).ideal ⟨_, hW⟩ := by
      rw [h_loc_1676]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [local_image_ideal_eq_top_off_component D hj _ hW hsub]
        exact le_top
    have h4 : (D.local_ideal_sheaf.comap (D.local_morphism i)).ideal V = (D.binary_coordinate_ideal i).ideal V := by
      rw [h1, h3, ← h2, binary_coordinate_ideal_comap D i]
    exact le_of_eq h4.symm

abbrev local_ideal_open (D : FiniteLocalIdeals T) (i : D.idx) : D.lie_word_functional_of_graph_condition.Opens :=
  (D.local_morphism i).opensRange

theorem local_morphism_range (D : FiniteLocalIdeals T) (i : D.idx) :
    Set.range (D.local_morphism i).base = Set.range (D.local_ideal_open i).ι.base :=
  (Scheme.Opens.range_ι (D.local_ideal_open i)).symm

abbrev local_open_iso (D : FiniteLocalIdeals T) (i : D.idx) :
    D.local_sq_error_cutoff_estimate i ≅ (D.local_ideal_open i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.local_morphism i) (D.local_ideal_open i).ι (local_morphism_range D i)

theorem local_open_iso_hom_comp_inclusion (D : FiniteLocalIdeals T) (i : D.idx) :
    (D.local_open_iso i).hom ≫ (D.local_ideal_open i).ι = D.local_morphism i := by
  show (IsOpenImmersion.isoOfRangeEq (D.local_morphism i) (D.local_ideal_open i).ι
      (local_morphism_range D i)).hom ≫ (D.local_ideal_open i).ι = D.local_morphism i
  simp

theorem local_projection_on_domain (D : FiniteLocalIdeals T) (i : D.idx) :
    (D.local_ideal_open i).ι ≫ D.local_ideals_projection = (D.local_open_iso i).inv ≫ (D.domains_open i).ι := by
  have h : (D.local_open_iso i).inv ≫ D.local_morphism i = (D.local_ideal_open i).ι := by
    simp [FiniteLocalIdeals.local_open_iso]
  rw [← h, Category.assoc, local_morphism_comp_projection]

theorem local_morphisms_jointly_surjective (D : FiniteLocalIdeals T) (x : ↥D.lie_word_functional_of_graph_condition) :
    ∃ (i : D.idx) (y : D.local_sq_error_cutoff_estimate i), (D.local_morphism i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.domains_open j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i).base y = x
  simpa using hx

theorem exists_local_ideal_open (D : FiniteLocalIdeals T) (x : ↥D.lie_word_functional_of_graph_condition) :
    ∃ i : D.idx, x ∈ D.local_ideal_open i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.domains_open j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.domains_open j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.domains_open j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.local_morphism i).base := ⟨y, hx'⟩
  exact hmem

theorem is_affine_open_local_ideal (D : FiniteLocalIdeals T) (i : D.idx) (h : IsAffineOpen (D.domains_open i)) :
    IsAffineOpen (D.local_ideal_open i) := by
  have hA : IsAffine ((D.domains_open i).toScheme) := h
  have hO : IsOpenImmersion (D.local_morphism i) := local_morphism_open_immersion D i
  exact isAffineOpen_opensRange (D.local_morphism i)

theorem local_ideal_comap_iso (D : FiniteLocalIdeals T) (i : D.idx) (J : D.lie_word_functional_of_graph_condition.IdealSheafData) :
    restrict_ideal_sheaf J (D.local_ideal_open i) = (J.comap (D.local_morphism i)).comap (D.local_open_iso i).inv := by
  have h : (D.local_open_iso i).inv ≫ D.local_morphism i = (D.local_ideal_open i).ι := by
    simp [FiniteLocalIdeals.local_open_iso]
  rw [restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp, h]

theorem local_ideal_eq_comap (D : FiniteLocalIdeals T) (i : D.idx) :
    restrict_ideal_sheaf D.local_ideal_sheaf (D.local_ideal_open i) =
      (D.binary_coordinate_ideal i).comap (D.local_open_iso i).inv := by
  rw [local_ideal_comap_iso D i D.local_ideal_sheaf, comap_local_ideal_sheaf D i]

theorem local_ideal_sheaf_eq_inf_images (D : FiniteLocalIdeals T) :
    D.local_ideal_sheaf = ⨅ i : D.idx, ideal_sheaf_image_1 (D.local_morphism i) (D.binary_coordinate_ideal i) :=
  rfl

theorem local_ideal_sheaf_le_image (D : FiniteLocalIdeals T) (i : D.idx) :
    D.local_ideal_sheaf ≤ ideal_sheaf_image_1 (D.local_morphism i) (D.binary_coordinate_ideal i) := by
  rw [local_ideal_sheaf_eq_inf_images]
  exact iInf_le _ i

theorem local_ideals_projection_condition (D : FiniteLocalIdeals T) :
    SchemeConstructions_1.cubic_splitting_scheme_morphism_condition D.local_ideals_projection := by
  intro x
  obtain ⟨i, hi⟩ := D.exists_local_ideal_open x
  refine ⟨D.local_ideal_open i, hi, ?_⟩
  rw [local_projection_on_domain D i]
  infer_instance

theorem restrict_comap_local_projection (D : FiniteLocalIdeals T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    restrict_ideal_sheaf (J.comap D.local_ideals_projection) (D.local_ideal_open i) =
      (restrict_ideal_sheaf J (D.domains_open i)).comap (D.local_open_iso i).inv := by
  rw [restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, local_projection_on_domain]

private theorem local_chart_comp_structure (D : FiniteLocalIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) :
    ((D.local_open_iso i).inv ≫ c.map) ≫ structure_morphism T.base n =
      (D.local_ideal_open i).ι ≫ (D.local_ideals_projection ≫ T.structure_morphism_to_spec) := by
  rw [Category.assoc, c.scheme_relation, ← Category.assoc, ← local_projection_on_domain,
    Category.assoc]

private theorem etale_local_chart (D : FiniteLocalIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) :
    Etale ((D.local_open_iso i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.scheme_compatibility_2
  have h2 : IsIso ((D.local_open_iso i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.local_open_iso i).inv) := inferInstance
  have h4 : Etale ((D.local_open_iso i).inv) := inferInstance
  infer_instance

def local_ideal_chart (D : FiniteLocalIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) :
    EtaleCoordinateChart (D.local_ideals_projection ≫ T.structure_morphism_to_spec) (D.local_ideal_open i) n where
  map := (D.local_open_iso i).inv ≫ c.map
  scheme_relation := local_chart_comp_structure D i c
  scheme_compatibility_2 := etale_local_chart D i c

theorem local_chart_map (D : FiniteLocalIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) :
    (D.local_ideal_chart i c).map = (D.local_open_iso i).inv ≫ c.map := rfl

theorem transport_coordinate_stratum_ideal (D : FiniteLocalIdeals T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) (S : Finset (Fin n)) :
    (D.local_ideal_chart i c).coordinate_stratum_ideal_1 S = (c.coordinate_stratum_ideal_1 S).comap (D.local_open_iso i).inv := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, local_chart_map,
    ← Scheme.IdealSheafData.comap_comp]

private theorem ideal_map_injective_of_bijective_1 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_loc_2160 : a = x := hinj hax
    rw [h_loc_2160] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_loc_2160 : a = x := hinj hax
    rw [h_loc_2160] at ha
    exact ha

private theorem top_le_opens_map_inclusion {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem open_inclusion_app_le {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (top_le_opens_map_inclusion V) = V.topIso.inv := by
  simp
  rfl

private theorem ideal_eq_of_comap_open_eq {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have exists_root_action_scalar := Scheme.IdealSheafData.comap_ideal_affine I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_opens_map_inclusion V)
  have grading_compatibility_of_conjugation := Scheme.IdealSheafData.comap_ideal_affine J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_opens_map_inclusion V)
  rw [h] at exists_root_action_scalar
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_opens_map_inclusion V))) := by
    rw [open_inclusion_app_le V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_opens_map_inclusion V))) := by
    rw [open_inclusion_app_le V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_map_injective_of_bijective_1 _ hinj hsurj (exists_root_action_scalar.symm.trans grading_compatibility_of_conjugation)

private theorem ideal_sheaf_ext_of_open_cover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine ideal_eq_of_comap_open_eq W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem ext_of_local_comap (D : FiniteLocalIdeals T) {J J' : D.lie_word_functional_of_graph_condition.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.local_morphism i) = J'.comap (D.local_morphism i)) : J = J' := by
  refine ideal_sheaf_ext_of_open_cover (fun i : D.idx => D.local_ideal_open i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.exists_local_ideal_open x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := local_ideal_comap_iso D i J
    have h2 := local_ideal_comap_iso D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem le_of_map_le_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have h_loc_11864 : b = a := hinj hba
  rwa [h_loc_11864] at hb

private theorem sections_le_of_restriction_le {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have shifted_commutator_sandwich_eq_zero := Scheme.IdealSheafData.comap_ideal_affine J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_opens_map_inclusion V)
  have mul_106 := Scheme.IdealSheafData.comap_ideal_affine J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_opens_map_inclusion V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [shifted_commutator_sandwich_eq_zero, mul_106, open_inclusion_app_le V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact le_of_map_le_of_bijective _ hinj hsurj hle

private theorem ideal_sheaf_le_of_local_sections_le {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem ideal_le_of_local_comap_le (D : FiniteLocalIdeals T) {J J' : D.lie_word_functional_of_graph_condition.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.local_morphism i) ≤ J'.comap (D.local_morphism i)) : J ≤ J' := by
  classical
  choose h_arg_2740 h_arg_13927 using D.exists_local_ideal_open
  refine ideal_sheaf_le_of_local_sections_le (fun y => D.local_ideal_open (h_arg_2740 y)) h_arg_13927 ?_
  intro y W hW h_le_5096
  refine sections_le_of_restriction_le W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.local_morphism (h_arg_2740 y)).base := by
    rw [Scheme.Opens.range_ι, local_morphism_range D (h_arg_2740 y), Scheme.Opens.range_ι]
    exact h_le_5096
  have hg : IsOpenImmersion.lift (D.local_morphism (h_arg_2740 y)) W.ι hrange ≫ D.local_morphism (h_arg_2740 y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.local_morphism (h_arg_2740 y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.local_morphism (h_arg_2740 y))).comap
        (IsOpenImmersion.lift (D.local_morphism (h_arg_2740 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.local_morphism (h_arg_2740 y))).comap
        (IsOpenImmersion.lift (D.local_morphism (h_arg_2740 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (h_arg_2740 y))

theorem local_ideals_projection_etale (D : FiniteLocalIdeals T) : Etale D.local_ideals_projection := by
  exact etale_open_family T.scheme D.domains_open

instance etale_local_ideals_projection (D : FiniteLocalIdeals T) : Etale D.local_ideals_projection :=
  local_ideals_projection_etale D

theorem smooth_local_ideals_projection_1 (D : FiniteLocalIdeals T) : Smooth D.local_ideals_projection := by
  have het : Etale D.local_ideals_projection := local_ideals_projection_etale D
  infer_instance

instance smooth_local_ideals_projection (D : FiniteLocalIdeals T) : Smooth D.local_ideals_projection :=
  smooth_local_ideals_projection_1 D

theorem flat_local_ideals_projection (D : FiniteLocalIdeals T) : Flat D.local_ideals_projection := by
  have he : Etale D.local_ideals_projection := local_ideals_projection_etale D
  have hs : Smooth D.local_ideals_projection := inferInstance
  infer_instance

theorem locally_finite_type_projection (D : FiniteLocalIdeals T) : LocallyOfFiniteType D.local_ideals_projection := by
  exact open_family_locally_finite_type T.scheme D.domains_open

instance locally_of_finite_type_local_ideals_projection (D : FiniteLocalIdeals T) : LocallyOfFiniteType D.local_ideals_projection :=
  locally_finite_type_projection D

theorem surjective_local_projection_of_cover (D : FiniteLocalIdeals T) (h : iSup D.domains_open = ⊤) :
    Surjective D.local_ideals_projection := by
  exact surjective_open_family_morphism T.scheme D.domains_open h

theorem affine_of_affine_local_domains (D : FiniteLocalIdeals T) (h : ∀ i : D.idx, IsAffineOpen (D.domains_open i)) :
    IsAffine D.lie_word_functional_of_graph_condition := by
  exact affine_open_family T.scheme D.domains_open h

private theorem spec_field_subsingleton (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem quasi_compact_local_projection_comp (D : FiniteLocalIdeals T)
    (h : ∀ i : D.idx, IsAffineOpen (D.domains_open i)) :
    QuasiCompact (D.local_ideals_projection ≫ T.structure_morphism_to_spec) := by
  have h_loc_18154 : IsAffine D.lie_word_functional_of_graph_condition := affine_of_affine_local_domains D h
  have hcs : CompactSpace ↥D.lie_word_functional_of_graph_condition := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := spec_field_subsingleton T.base
  exact AlgebraicGeometry.quasi_compact_of_subsingleton_target
    (D.local_ideals_projection ≫ T.structure_morphism_to_spec)

theorem local_ideal_condition_of_coordinate_charts (D : FiniteLocalIdeals T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n),
      D.binary_coordinate_ideal i = ⊤ ∨ ∃ j : Fin n, D.binary_coordinate_ideal i = c.coordinate_stratum_ideal_1 {j}) :
    ideal_sheaf_over_field_condition (D.local_ideals_projection ≫ T.structure_morphism_to_spec) D.local_ideal_sheaf := by
  refine SchemeGeometry_7.field_condition_of_coordinate_stratum D.local_ideal_sheaf ?_
  intro x
  obtain ⟨i, hi⟩ := D.exists_local_ideal_open x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.local_ideal_open i, hi, n, D.local_ideal_chart i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [local_ideal_eq_comap D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [local_ideal_eq_comap D i, hj]
    exact (transport_coordinate_stratum_ideal D i c {j}).symm

theorem local_coordinate_chart_condition (D : FiniteLocalIdeals T)
    (halt : ∀ i : D.idx, D.binary_coordinate_ideal i = ⊤ ∨
      ∃ (n : ℕ) (c : EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n) (j : Fin n),
        D.binary_coordinate_ideal i = c.coordinate_stratum_ideal_1 {j})
    (h_loc_84 : ∀ i : D.idx, ∃ n : ℕ, Nonempty (EtaleCoordinateChart T.structure_morphism_to_spec (D.domains_open i) n)) :
    ideal_sheaf_over_field_condition (D.local_ideals_projection ≫ T.structure_morphism_to_spec) D.local_ideal_sheaf := by
  refine local_ideal_condition_of_coordinate_charts D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := h_loc_84 i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem open_immersion_base_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem open_immersion_base_is_open_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem open_immersion_range_is_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem closure_image_inter_range_subset_image {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, period_pairing_add_left_1⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (period_pairing_add_left_1.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem image_subset_of_closure_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact closure_image_inter_range_subset_image hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem clopen_range_factorization {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (h_arg_10241 : IsClosed (Set.range φ))
    (h_arg_3995 : IsOpen (Set.range φ)) (h_cont_69 : Continuous φ)
    (h_inj_116 : Function.Injective ψ) (h_arg_13412 : IsOpenMap ψ)
    {Z Z' : Set Y} (int_109 : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (h_arg_3945 : z ∈ Z') (h_loc_3506 : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have h_subset_143 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, h_arg_14762, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ h_arg_3995
      h_arg_10241.isOpen_compl ⟨z, h_arg_3945, h_loc_3506⟩ ⟨w, h_arg_14762, hwP⟩
    exact rat_norm_inv_two_le_one tangent_size_one_of_height_axioms
  have h_loc_8148 : Z ⊆ Set.range φ := hsub.trans h_subset_143
  have h_loc_4610 : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset h_loc_8148
  have h_loc_17837 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset h_subset_143
  have h_loc_2541 : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← h_loc_2541 (φ ⁻¹' Z), ← h_loc_2541 (φ ⁻¹' Z'), h_loc_4610, h_loc_17837]
    exact heq
  have hlo_102 : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (image_subset_of_closure_subset h_inj_116 h_arg_13412 (hZ'.preimage h_cont_69) h1.le)
      (image_subset_of_closure_subset h_inj_116 h_arg_13412 (int_109.preimage h_cont_69) h1.ge)
  have h_mem_503 : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr h_inj_116 hlo_102
  rw [← h_loc_4610, ← h_loc_17837, h_mem_503]

private theorem to_nat_mono_of_lt_top {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    encode_extended_order a ≤ encode_extended_order b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, dimension_index_bot]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have hne_101 : b ≠ ⊥ := by
      intro analytic_polynomial_condition_of_special_linear
      rw [analytic_polynomial_condition_of_special_linear, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp hne_101
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have h_ne_213 : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [succ_bound_coe, succ_bound_coe]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn h_ne_213) 1

theorem local_scheme_complexity_le (D : FiniteLocalIdeals T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    scheme_complexity D.lie_word_functional_of_graph_condition ≤ scheme_complexity T.scheme := by
  have entry_bound_and_exists_pullback : topologicalKrullDim ↥D.lie_word_functional_of_graph_condition ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.lie_word_functional_of_graph_condition) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.local_ideals_projection.base '' (Z : Set ↥D.lie_word_functional_of_graph_condition)),
        IsIrreducible.closure
          (Z.2.image ⇑D.local_ideals_projection.base
            (TopCat.Hom.hom D.local_ideals_projection.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.lie_word_functional_of_graph_condition) ⊆ (Z' : Set ↥D.lie_word_functional_of_graph_condition) := SetLike.coe_subset_coe.mpr hlt.le
    have h_loc_22040 : ⇑D.local_ideals_projection.base '' (Z : Set ↥D.lie_word_functional_of_graph_condition) ⊆
        ⇑D.local_ideals_projection.base '' (Z' : Set ↥D.lie_word_functional_of_graph_condition) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono h_loc_22040)) (fun h_loc_5482 => ?_)
    have nonvanishing_on_closed_ball_of_frequently : closure (⇑D.local_ideals_projection.base '' (Z : Set ↥D.lie_word_functional_of_graph_condition))
        = closure (⇑D.local_ideals_projection.base '' (Z' : Set ↥D.lie_word_functional_of_graph_condition)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) h_loc_5482
    have h_irred_34 : IsIrreducible (Z' : Set ↥D.lie_word_functional_of_graph_condition) := Z'.2
    obtain ⟨z, h_arg_3945⟩ := h_irred_34.nonempty
    obtain ⟨i, y, hy⟩ := D.local_morphisms_jointly_surjective z
    have hclosed : IsClosed (Set.range ⇑(D.local_morphism i).base) :=
      SchemeGeometry_7.sigma_inclusion_range_closed ..
    have hcomp : ∀ x : ↥(D.local_sq_error_cutoff_estimate i),
        ⇑D.local_ideals_projection.base (⇑(D.local_morphism i).base x) = ⇑(D.domains_open i).ι.base x := fun x =>
      congrArg (fun f : D.local_sq_error_cutoff_estimate i ⟶ T.scheme => ⇑f.base x) (local_morphism_comp_projection D i)
    have h_loc_13163 : (Z : Set ↥D.lie_word_functional_of_graph_condition) = (Z' : Set ↥D.lie_word_functional_of_graph_condition) :=
      clopen_range_factorization (g := ⇑D.local_ideals_projection.base) (φ := ⇑(D.local_morphism i).base)
        (ψ := ⇑(D.domains_open i).ι.base) hcomp hclosed
        (open_immersion_range_is_open (D.local_morphism i))
        (TopCat.Hom.hom (D.local_morphism i).base).continuous
        (open_immersion_base_injective (D.domains_open i).ι)
        (open_immersion_base_is_open_map (D.domains_open i).ι)
        Z.3 Z'.3 h_irred_34 h_arg_3945 ⟨y, hy⟩ hsub nonvanishing_on_closed_ball_of_frequently
    exact hlt.ne (SetLike.coe_injective h_loc_13163)
  rw [scheme_complexity_eq, scheme_complexity_eq]
  exact to_nat_mono_of_lt_top entry_bound_and_exists_pullback h

end FiniteLocalIdeals

end SchemeGeometry_1

end SchemeGeometry_7

end
