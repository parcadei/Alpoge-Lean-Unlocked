import Mathlib
import R.ReesConstantLocalization_M20593
import R.AffineBlowupCondition_M21950
import R.LiftUnique_M92452
import R.AppLeTopEqAppTop_M41228
import R.ExistsAlgebraicallyClosedLift_M27521
import R.MemSupportComapOfMemSupport_M17658
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry_7

private theorem map_inv_map_hom_ideal {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem ideal_morphism_condition.exists_common_number_field {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def ideal_morphism_condition.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) : W ⟶ X' :=
  (h.exists_common_number_field g hg).choose

theorem ideal_morphism_condition.free_algebra_lift_comp {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.exists_common_number_field g hg).choose_spec

end

theorem ideal_morphism_condition.scheme_lift_unique {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : ideal_sheaf_condition_3 (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.lift_unique_1 hg ha hb

theorem ideal_morphism_condition.ideal_morphism_comp_iso {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) (e : X ≅ Y) :
    ideal_morphism_condition (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem ideal_morphism_condition.ideal_morphism_condition_open_pullback {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : ideal_morphism_condition π I) (f : U ⟶ X) [IsOpenImmersion f] :
    ideal_morphism_condition (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.marked_transform_pullback (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem exists_ideal_morphism_spec_ring (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), ideal_morphism_condition π I := by
  obtain ⟨J, blo_104⟩ : ∃ J : Ideal R, ideal_sheaf_of_ideal J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [spec_ideal_top_eq_map, map_inv_map_hom_ideal]
  refine ⟨ideal_scheme J, SchemeBlowup.ideal_scheme_morphism J, ?_⟩
  rw [← blo_104]
  exact affine_blowup_condition J

theorem exists_ideal_morphism_spec (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), ideal_morphism_condition π I :=
  exists_ideal_morphism_spec_ring (R : Type u) I

theorem exists_ideal_morphism (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), ideal_morphism_condition π I := by
  obtain ⟨Y, π, hπ⟩ := exists_ideal_morphism_spec Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.ideal_morphism_comp_iso X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem comp_base_apply_1 {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem open_inclusion_mem {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem ideal_condition_comp_open {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : ideal_sheaf_condition_3 (I.comap z)) :
    ideal_sheaf_condition_3 (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.marked_transform_pullback u

private theorem range_id_base (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem pullback_hom_ext_of_comp_eq {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def ideal_locus_factorization {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ ideal_sheaf_condition_3 (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), ideal_sheaf_condition_3 (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem lift_unique_on_range {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : ideal_locus_factorization I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : ideal_sheaf_condition_3 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def lift_to_principalization {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : ideal_locus_factorization I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : ideal_sheaf_condition_3 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem lift_comp_eq {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : ideal_locus_factorization I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : ideal_sheaf_condition_3 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    lift_to_principalization hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem ideal_condition_comp_open_inclusion {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : ideal_morphism_condition p (I.comap W.ι)) : ideal_locus_factorization I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy h_loc_23522
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact h_loc_23522
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : ideal_sheaf_condition_3 ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have h_ne_zero_1195 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have h_loc_11670 : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, h_ne_zero_1195, hfac]
      exact (cancel_mono W.ι).mp h_loc_11670

private theorem ideal_condition_restrict_intersection {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : ideal_locus_factorization I S z) (T : X.Opens) :
    ideal_locus_factorization I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [comp_base_apply_1]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact open_inclusion_mem (z ⁻¹ᵁ T) p
  · exact ideal_condition_comp_open I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← comp_base_apply_1, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have h_ne_zero_1195 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact h_ne_zero_1195
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem exists_affine_ideal_morphism {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      ideal_morphism_condition p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact exists_ideal_morphism _ _

private noncomputable def affine_ideal_scheme {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (exists_affine_ideal_morphism I U).choose

private noncomputable def affine_chart_projection {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affine_ideal_scheme I U ⟶ (U : X.Opens).toScheme :=
  (exists_affine_ideal_morphism I U).choose_spec.choose

private theorem chart_ideal_morphism_condition {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ideal_morphism_condition (affine_chart_projection I U) (I.comap (U : X.Opens).ι) :=
  (exists_affine_ideal_morphism I U).choose_spec.choose_spec

private noncomputable def primitive_localization_map {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    affine_ideal_scheme I U ⟶ X :=
  affine_chart_projection I U ≫ (U : X.Opens).ι

private theorem primitive_localization_property {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ideal_locus_factorization I (U : X.Opens) (primitive_localization_map I U) :=
  ideal_condition_comp_open_inclusion (chart_ideal_morphism_condition I U)

private noncomputable def chart_overlap_open {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (affine_ideal_scheme I i).Opens :=
  (primitive_localization_map I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def overlap_to_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (chart_overlap_open I i j).toScheme ⟶ affine_ideal_scheme I i :=
  (chart_overlap_open I i j).ι

private theorem overlap_to_chart_eq_inclusion {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlap_to_chart I i j = (chart_overlap_open I i j).ι := rfl

private theorem open_immersion_overlap_to_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (overlap_to_chart I i j) := by
  rw [overlap_to_chart_eq_inclusion]
  infer_instance

private noncomputable def overlap_structure_morphism {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (chart_overlap_open I i j).toScheme ⟶ X :=
  overlap_to_chart I i j ≫ primitive_localization_map I i

private theorem overlap_map_eq_comp {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlap_structure_morphism I i j = overlap_to_chart I i j ≫ primitive_localization_map I i := rfl

private theorem overlap_chart_condition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    ideal_locus_factorization I ((i : X.Opens) ⊓ (j : X.Opens)) (overlap_structure_morphism I i j) :=
  ideal_condition_restrict_intersection (primitive_localization_property I i) (j : X.Opens)

private theorem overlap_base_mem_inf {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (chart_overlap_open I i j).toScheme) :
    (overlap_structure_morphism I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (overlap_chart_condition I i j).1 (Set.mem_range_self p)

private theorem overlap_range_subset_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(overlap_structure_morphism I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (overlap_base_mem_inf I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (overlap_base_mem_inf I i j p)).1⟩

private noncomputable def overlap_transition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (chart_overlap_open I i j).toScheme ⟶ (chart_overlap_open I j i).toScheme :=
  lift_to_principalization (overlap_chart_condition I j i) (overlap_structure_morphism I i j)
    (overlap_chart_condition I i j).2.1 (overlap_range_subset_intersection I i j)

private theorem overlap_swap_comp {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlap_transition I i j ≫ overlap_structure_morphism I j i = overlap_structure_morphism I i j :=
  lift_comp_eq _ _ _ _

private theorem is_iso_overlap_to_self {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (overlap_to_chart I i i) := by
  have := open_immersion_overlap_to_chart I i i
  have e2 : ((chart_overlap_open I i i : (affine_ideal_scheme I i).Opens) : Set (affine_ideal_scheme I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (primitive_localization_map I i).base v ∈ (i : X.Opens)
    exact (primitive_localization_property I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(overlap_to_chart I i i).base
      = Set.range ⇑(𝟙 (affine_ideal_scheme I i) : affine_ideal_scheme I i ⟶ affine_ideal_scheme I i).base := by
    rw [overlap_to_chart_eq_inclusion, Scheme.Opens.range_ι, e2, range_id_base]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (overlap_to_chart I i i) (𝟙 (affine_ideal_scheme I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem overlap_transition_self {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    overlap_transition I i i = 𝟙 ((chart_overlap_open I i i).toScheme) := by
  have := open_immersion_overlap_to_chart I i i
  rw [← cancel_mono (overlap_to_chart I i i)]
  refine lift_unique_on_range (primitive_localization_property I i) (overlap_structure_morphism I i i)
    (overlap_chart_condition I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (overlap_base_mem_inf I i i p)).1
  · rw [Category.assoc, ← overlap_map_eq_comp, overlap_swap_comp]
  · rw [Category.id_comp, ← overlap_map_eq_comp]

private noncomputable def triple_overlap_projection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (overlap_to_chart I i j) (overlap_to_chart I i k) ⟶ X :=
  pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_structure_morphism I i j

private theorem triple_overlap_map_eq_fst_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_projection I i j k
      = pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_structure_morphism I i j := rfl

private theorem triple_overlap_ideal_condition {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    ideal_sheaf_condition_3 (I.comap (triple_overlap_projection I i j k)) := by
  have := open_immersion_overlap_to_chart I i j
  have := open_immersion_overlap_to_chart I i k
  have h : triple_overlap_projection I i j k
      = (pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_to_chart I i j)
        ≫ primitive_localization_map I i := by
    rw [triple_overlap_map_eq_fst_comp, overlap_map_eq_comp, Category.assoc]
  rw [h]
  exact ideal_condition_comp_open I _ (primitive_localization_map I i) (primitive_localization_property I i).2.1

private theorem triple_overlap_base_mem_inf {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlap_to_chart I i j) (overlap_to_chart I i k))) :
    (triple_overlap_projection I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [triple_overlap_map_eq_fst_comp, comp_base_apply_1]
  exact (overlap_chart_condition I i j).1 (Set.mem_range_self _)

private theorem triple_overlap_mem_outer_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (overlap_to_chart I i j) (overlap_to_chart I i k))) :
    (triple_overlap_projection I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : triple_overlap_projection I i j k
      = pullback.snd (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_structure_morphism I i k := by
    rw [triple_overlap_map_eq_fst_comp, overlap_map_eq_comp, overlap_map_eq_comp, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, comp_base_apply_1]
  exact (overlap_chart_condition I i k).1 (Set.mem_range_self _)

private theorem triple_overlap_range_subset_left {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_overlap_projection I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (triple_overlap_base_mem_inf I i j k p)).1

private theorem triple_overlap_range_subset_middle {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_overlap_projection I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (triple_overlap_base_mem_inf I i j k p)).2

private theorem triple_overlap_range_subset_intersection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(triple_overlap_projection I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (triple_overlap_base_mem_inf I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (triple_overlap_mem_outer_intersection I i j k p)).2⟩

private noncomputable def triple_overlap_map {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlap_to_chart I i j) (overlap_to_chart I i k) ⟶ (chart_overlap_open I j k).toScheme :=
  lift_to_principalization (overlap_chart_condition I j k) (triple_overlap_projection I i j k)
    (triple_overlap_ideal_condition I i j k) (triple_overlap_range_subset_intersection I i j k)

private theorem triple_overlap_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_map I i j k ≫ overlap_structure_morphism I j k = triple_overlap_projection I i j k :=
  lift_comp_eq _ _ _ _

private theorem overlap_transition_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_map I i j k ≫ overlap_to_chart I j k
      = (pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_transition I i j)
        ≫ overlap_to_chart I j i := by
  refine lift_unique_on_range (primitive_localization_property I j) (triple_overlap_projection I i j k)
    (triple_overlap_ideal_condition I i j k) (triple_overlap_range_subset_middle I i j k) ?_ ?_
  · rw [Category.assoc, ← overlap_map_eq_comp, triple_overlap_comp]
  · rw [Category.assoc, ← overlap_map_eq_comp, Category.assoc, overlap_swap_comp,
      triple_overlap_map_eq_fst_comp]

private noncomputable def triple_overlap_rotation {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (overlap_to_chart I i j) (overlap_to_chart I i k)
      ⟶ pullback (overlap_to_chart I j k) (overlap_to_chart I j i) :=
  pullback.lift (triple_overlap_map I i j k)
    (pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_transition I i j)
    (overlap_transition_comp I i j k)

private theorem triple_overlap_compatibility {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_rotation I i j k
      = pullback.lift (triple_overlap_map I i j k)
          (pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_transition I i j)
          (overlap_transition_comp I i j k) := rfl

private theorem triple_transition_comp_fst {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_rotation I i j k ≫ pullback.snd (overlap_to_chart I j k) (overlap_to_chart I j i)
      = pullback.fst (overlap_to_chart I i j) (overlap_to_chart I i k) ≫ overlap_transition I i j := by
  rw [triple_overlap_compatibility]
  exact pullback.lift_snd _ _ _

private theorem triple_overlap_transition_comp {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    triple_overlap_rotation I i j k ≫ triple_overlap_projection I j k i
      = triple_overlap_projection I i j k := by
  rw [triple_overlap_map_eq_fst_comp, triple_overlap_compatibility, ← Category.assoc, pullback.lift_fst,
    triple_overlap_comp]

private theorem triple_transition_cocycle {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    triple_overlap_rotation I i j k ≫ triple_overlap_rotation I j k i ≫ triple_overlap_rotation I k i j
      = 𝟙 (pullback (overlap_to_chart I i j) (overlap_to_chart I i k)) := by
  have := open_immersion_overlap_to_chart I i j
  have := open_immersion_overlap_to_chart I i k
  refine pullback_hom_ext_of_comp_eq (overlap_to_chart I i j) (overlap_to_chart I i k) ?_
  refine lift_unique_on_range (primitive_localization_property I i) (triple_overlap_projection I i j k)
    (triple_overlap_ideal_condition I i j k) (triple_overlap_range_subset_left I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← overlap_map_eq_comp, ← triple_overlap_map_eq_fst_comp, triple_overlap_transition_comp,
      triple_overlap_transition_comp, triple_overlap_transition_comp]
  · simp only [Category.id_comp, Category.assoc]
    rw [← overlap_map_eq_comp, ← triple_overlap_map_eq_fst_comp]

private noncomputable def ideal_sheaf_glue_data {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => affine_ideal_scheme I i
      V := fun p => (chart_overlap_open I p.1 p.2).toScheme
      f := fun i j => overlap_to_chart I i j
      f_mono := fun i j => by
        have := open_immersion_overlap_to_chart I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := open_immersion_overlap_to_chart I i j
        have := open_immersion_overlap_to_chart I i k
        infer_instance
      f_id := fun i => is_iso_overlap_to_self I i
      t := fun i j => overlap_transition I i j
      t_id := fun i => overlap_transition_self I i
      t' := fun i j k => triple_overlap_rotation I i j k
      t_fac := fun i j k => triple_transition_comp_fst I i j k
      cocycle := fun i j k => triple_transition_cocycle I i j k }
  f_open := fun i j => open_immersion_overlap_to_chart I i j

private noncomputable def glued_blowup {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (ideal_sheaf_glue_data I).glued

private noncomputable def affine_chart_morphism_1 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : affine_ideal_scheme I i ⟶ glued_blowup I :=
  (ideal_sheaf_glue_data I).ι i

private theorem open_immersion_affine_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (affine_chart_morphism_1 I i) :=
  (ideal_sheaf_glue_data I).ι_isOpenImmersion i

private theorem overlap_chart_gluing {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    overlap_transition I i j ≫ overlap_to_chart I j i ≫ affine_chart_morphism_1 I j
      = overlap_to_chart I i j ≫ affine_chart_morphism_1 I i :=
  (ideal_sheaf_glue_data I).glue_condition i j

private theorem exists_affine_chart_preimage_1 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : glued_blowup I) :
    ∃ (j : X.affineOpens) (y : affine_ideal_scheme I j), (affine_chart_morphism_1 I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (ideal_sheaf_glue_data I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem chart_projections_agree_on_pullback {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) ≫ primitive_localization_map I x
      = pullback.snd (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) ≫ primitive_localization_map I y := by
  obtain ⟨m, hm1, par_101⟩ := PullbackCone.IsLimit.lift' ((ideal_sheaf_glue_data I).vPullbackConeIsLimit x y)
    (pullback.fst (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y))
    (pullback.snd (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y)) pullback.condition
  have e1 : m ≫ overlap_to_chart I x y = pullback.fst (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) := hm1
  have e2 : m ≫ (overlap_transition I x y ≫ overlap_to_chart I y x)
      = pullback.snd (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) := par_101
  have key : overlap_to_chart I x y ≫ primitive_localization_map I x
      = (overlap_transition I x y ≫ overlap_to_chart I y x) ≫ primitive_localization_map I y := by
    rw [Category.assoc]
    exact (overlap_swap_comp I x y).symm
  have A : pullback.fst (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) ≫ primitive_localization_map I x
      = m ≫ (overlap_to_chart I x y ≫ primitive_localization_map I x) :=
    (congrArg (fun t => t ≫ primitive_localization_map I x) e1).symm.trans
      (Category.assoc m (overlap_to_chart I x y) (primitive_localization_map I x))
  have B : pullback.snd (affine_chart_morphism_1 I x) (affine_chart_morphism_1 I y) ≫ primitive_localization_map I y
      = m ≫ ((overlap_transition I x y ≫ overlap_to_chart I y x) ≫ primitive_localization_map I y) :=
    (congrArg (fun t => t ≫ primitive_localization_map I y) e2).symm.trans
      (Category.assoc m (overlap_transition I x y ≫ overlap_to_chart I y x) (primitive_localization_map I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def ideal_scheme_projection {X : Scheme.{u}} (I : X.IdealSheafData) :
    glued_blowup I ⟶ X :=
  (ideal_sheaf_glue_data I).openCover.glueMorphisms (fun i => primitive_localization_map I i)
    (fun x y => chart_projections_agree_on_pullback I x y)

private theorem chart_comp_projection {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : affine_chart_morphism_1 I i ≫ ideal_scheme_projection I = primitive_localization_map I i :=
  (ideal_sheaf_glue_data I).openCover.ι_glueMorphisms _ _ i

private theorem projection_apply_chart {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : affine_ideal_scheme I i) :
    (ideal_scheme_projection I).base ((affine_chart_morphism_1 I i).base v) = (primitive_localization_map I i).base v := by
  rw [← comp_base_apply_1, chart_comp_projection]

private theorem mem_chart_range_of_projection_mem {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : glued_blowup I) (hp : (ideal_scheme_projection I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(affine_chart_morphism_1 I i).base := by
  obtain ⟨j, y, hy⟩ := exists_affine_chart_preimage_1 I p
  have h1 : (primitive_localization_map I j).base y ∈ (i : X.Opens) := by
    rw [← projection_apply_chart I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(overlap_to_chart I j i).base := by
    rw [overlap_to_chart_eq_inclusion, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, wed_100⟩ := h2
  have hcb : (overlap_transition I j i ≫ overlap_to_chart I i j ≫ affine_chart_morphism_1 I i).base v
      = (overlap_to_chart I j i ≫ affine_chart_morphism_1 I j).base v := by
    rw [overlap_chart_gluing I j i]
  rw [comp_base_apply_1, comp_base_apply_1, comp_base_apply_1] at hcb
  refine ⟨(overlap_to_chart I i j).base ((overlap_transition I j i).base v), ?_⟩
  rw [hcb, wed_100]
  exact hy

private theorem chart_lifts_unique_on_overlap {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : ideal_sheaf_condition_3 (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {affine_relation_system_and : P ⟶ affine_ideal_scheme I x} {ay : P ⟶ affine_ideal_scheme I y}
    (hax : affine_relation_system_and ≫ primitive_localization_map I x = q) (hay : ay ≫ primitive_localization_map I y = q) :
    affine_relation_system_and ≫ affine_chart_morphism_1 I x = ay ≫ affine_chart_morphism_1 I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : lift_to_principalization (overlap_chart_condition I x y) q hq hxy ≫ overlap_structure_morphism I x y = q :=
    lift_comp_eq _ _ _ _
  have e1 : affine_relation_system_and = lift_to_principalization (overlap_chart_condition I x y) q hq hxy ≫ overlap_to_chart I x y := by
    refine lift_unique_on_range (primitive_localization_property I x) q hq hx hax ?_
    rw [Category.assoc, ← overlap_map_eq_comp, hb1]
  have e2 : ay = (lift_to_principalization (overlap_chart_condition I x y) q hq hxy ≫ overlap_transition I x y)
      ≫ overlap_to_chart I y x := by
    refine lift_unique_on_range (primitive_localization_property I y) q hq hy hay ?_
    rw [Category.assoc, ← overlap_map_eq_comp, Category.assoc, overlap_swap_comp, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← overlap_chart_gluing I x y]

private noncomputable def preimage_affine_open {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def extend_derivation_2 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (preimage_affine_open g i).toScheme ⟶ X :=
  (preimage_affine_open g i).ι ≫ g

private theorem preimage_affine_map_eq {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    extend_derivation_2 g i = (preimage_affine_open g i).ι ≫ g := rfl

private theorem local_lift_ideal_condition {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (i : X.affineOpens) :
    ideal_sheaf_condition_3 (I.comap (extend_derivation_2 g i)) :=
  ideal_condition_comp_open I _ g hg

private theorem range_restriction_subset {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(extend_derivation_2 g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [preimage_affine_map_eq, comp_base_apply_1]
  exact open_inclusion_mem (preimage_affine_open g i) p

private noncomputable def local_ideal_lift {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (i : X.affineOpens) :
    (preimage_affine_open g i).toScheme ⟶ affine_ideal_scheme I i :=
  lift_to_principalization (primitive_localization_property I i) (extend_derivation_2 g i) (local_lift_ideal_condition I g hg i)
    (range_restriction_subset g i)

private theorem local_lift_comp_projection {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (i : X.affineOpens) :
    local_ideal_lift I g hg i ≫ primitive_localization_map I i = extend_derivation_2 g i :=
  lift_comp_eq _ _ _ _

private noncomputable def pullback_open_cover {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (preimage_affine_open g i).toScheme)
    (fun i => (preimage_affine_open g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.exists_affine_open_mem (g.base w)
      have hw : w ∈ Set.range ⇑(preimage_affine_open g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, wed_100⟩ := hw
      exact ⟨i, v, wed_100⟩)

private theorem hom_ext_preimage_affine {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (preimage_affine_open g i).ι ≫ a = (preimage_affine_open g i).ι ≫ b) : a = b := by
  refine (pullback_open_cover g).hom_ext a b (fun i => ?_)
  exact h i

private theorem local_lifts_agree_on_pullback {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ (local_ideal_lift I g hg x ≫ affine_chart_morphism_1 I x)
      = pullback.snd (preimage_affine_open g x).ι (preimage_affine_open g y).ι
        ≫ (local_ideal_lift I g hg y ≫ affine_chart_morphism_1 I y) := by
  have hxy : pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x
      = pullback.snd (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g y := by
    rw [preimage_affine_map_eq, preimage_affine_map_eq, ← Category.assoc, ← Category.assoc, pullback.condition]
  have h_loc_21380 : ideal_sheaf_condition_3 (I.comap
      (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x)) := by
    have h : pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x
        = (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ (preimage_affine_open g x).ι) ≫ g := by
      rw [preimage_affine_map_eq, Category.assoc]
    rw [h]
    exact ideal_condition_comp_open I _ g hg
  have hrx : Set.range ⇑(pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply_1]
    exact range_restriction_subset g x (Set.mem_range_self _)
  have h_loc_23522 : Set.range ⇑(pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [comp_base_apply_1]
    exact range_restriction_subset g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine chart_lifts_unique_on_overlap I x y
    (pullback.fst (preimage_affine_open g x).ι (preimage_affine_open g y).ι ≫ extend_derivation_2 g x) h_loc_21380 hrx h_loc_23522 ?_ ?_
  · rw [Category.assoc, local_lift_comp_projection]
  · rw [Category.assoc, local_lift_comp_projection, hxy]

private noncomputable def lift_of_invertible_pullback {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) : W ⟶ glued_blowup I :=
  (pullback_open_cover g).glueMorphisms (fun i => local_ideal_lift I g hg i ≫ affine_chart_morphism_1 I i)
    (fun x y => local_lifts_agree_on_pullback I g hg x y)

private theorem restriction_global_lift {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (i : X.affineOpens) :
    (preimage_affine_open g i).ι ≫ lift_of_invertible_pullback I g hg = local_ideal_lift I g hg i ≫ affine_chart_morphism_1 I i :=
  (pullback_open_cover g).ι_glueMorphisms _ _ i

private theorem glued_lift_comp_projection {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) : lift_of_invertible_pullback I g hg ≫ ideal_scheme_projection I = g := by
  refine hom_ext_preimage_affine g (lift_of_invertible_pullback I g hg ≫ ideal_scheme_projection I) g (fun i => ?_)
  rw [← Category.assoc, restriction_global_lift, Category.assoc, chart_comp_projection, local_lift_comp_projection,
    preimage_affine_map_eq]

private theorem glued_lift_unique {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : ideal_sheaf_condition_3 (I.comap g)) (b : W ⟶ glued_blowup I)
    (hb : b ≫ ideal_scheme_projection I = g) : b = lift_of_invertible_pullback I g hg := by
  refine hom_ext_preimage_affine g b (lift_of_invertible_pullback I g hg) (fun i => ?_)
  rw [restriction_global_lift]
  have hr : Set.range ⇑((preimage_affine_open g i).ι ≫ b).base ⊆ Set.range ⇑(affine_chart_morphism_1 I i).base := by
    rintro _ ⟨p, rfl⟩
    refine mem_chart_range_of_projection_mem I i _ ?_
    rw [← comp_base_apply_1, Category.assoc, hb]
    exact range_restriction_subset g i (Set.mem_range_self p)
  have := open_immersion_affine_chart I i
  have hc : IsOpenImmersion.lift (affine_chart_morphism_1 I i) ((preimage_affine_open g i).ι ≫ b) hr ≫ affine_chart_morphism_1 I i
      = (preimage_affine_open g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have nor_101 : IsOpenImmersion.lift (affine_chart_morphism_1 I i) ((preimage_affine_open g i).ι ≫ b) hr ≫ primitive_localization_map I i
      = extend_derivation_2 g i := by
    rw [← chart_comp_projection I i, ← Category.assoc, hc, Category.assoc, hb, preimage_affine_map_eq]
  have hc3 : IsOpenImmersion.lift (affine_chart_morphism_1 I i) ((preimage_affine_open g i).ι ≫ b) hr
      = local_ideal_lift I g hg i :=
    lift_unique_on_range (primitive_localization_property I i) (extend_derivation_2 g i) (local_lift_ideal_condition I g hg i)
      (range_restriction_subset g i) nor_101 (local_lift_comp_projection I g hg i)
  rw [← hc, hc3]

private theorem glued_projection_ideal_condition {X : Scheme.{u}} (I : X.IdealSheafData) :
    ideal_morphism_condition (ideal_scheme_projection I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (affine_chart_morphism_1 I i) := fun i =>
      open_immersion_affine_chart I i
    refine ideal_sheaf_condition_3.ideal_morphism_of_open_cover (I.comap (ideal_scheme_projection I))
      (fun i => affine_ideal_scheme I i) (fun i => affine_chart_morphism_1 I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := exists_affine_chart_preimage_1 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, chart_comp_projection]
      exact (primitive_localization_property I i).2.1
  · intro W g hg
    exact ⟨lift_of_invertible_pullback I g hg, glued_lift_comp_projection I g hg,
      fun b hb => glued_lift_unique I g hg b hb⟩

theorem exists_ideal_morphism_1 (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), ideal_morphism_condition π I :=
  ⟨glued_blowup I, ideal_scheme_projection I, glued_projection_ideal_condition I⟩

noncomputable section

noncomputable def exists_extended_bound_model {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (exists_ideal_morphism_1 X I).choose

noncomputable def exists_extended_bound_model.proj {X : Scheme.{u}} (I : X.IdealSheafData) : exists_extended_bound_model I ⟶ X :=
  (exists_ideal_morphism_1 X I).choose_spec.choose

end

theorem exists_extended_bound_model.projection_ideal_compatible {X : Scheme.{u}} (I : X.IdealSheafData) :
    ideal_morphism_condition (exists_extended_bound_model.proj I) I :=
  (exists_ideal_morphism_1 X I).choose_spec.choose_spec

end SchemeGeometry_7
