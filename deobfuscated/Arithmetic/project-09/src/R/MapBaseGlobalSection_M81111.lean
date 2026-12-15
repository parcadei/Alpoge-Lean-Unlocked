import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.QuasiCompactIdealInclusion_M43716
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SmoothRestriction_M20984
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.AffineCoordinatePrecomp_M25199
import R.ProjectionCompStructure_M24582
import R.ReindexCompStructureMorphism_M43004
import R.AnalyticAtMatrixOf_M30912
import R.SectionInducedMorphismComp_M91250
import R.PlaneInterpolationBound_M40628
import R.RightInjectionRangeEqualsLeftComplemen_M83389
import R.StableUnderBaseChangedEndomorphism_M91027
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

def base_to_global_sections {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem exists_affine_coordinate_map (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : ambient_scheme_1 k M ⟶ ambient_scheme_1 k M,
      f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, affine_coordinate_section f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (distinguished_global_section k M) =
          distinguished_global_section k M +
            base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [coordinate_eq_app_top]
  · simp

def scalar_endomorphism (k : Type u) [Field k] (M : ℕ) (a : k) : ambient_scheme_1 k M ⟶ ambient_scheme_1 k M :=
  (exists_affine_coordinate_map k M a).choose

@[simp]
theorem affine_endomorphism_over_base (k : Type u) [Field k] (M : ℕ) (a : k) :
    scalar_endomorphism k M a ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_affine_coordinate_map k M a).choose_spec.1

theorem structure_morphism_comp_eq (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    scalar_endomorphism k M a ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, affine_endomorphism_over_base]

theorem affine_chart_left_coord (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    affine_coordinate_section (scalar_endomorphism k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_affine_coordinate_map k M a).choose_spec.2.1 b

theorem affine_chart_translate (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M a))) (distinguished_global_section k M) =
      distinguished_global_section k M +
        base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (exists_affine_coordinate_map k M a).choose_spec.2.2

private theorem constant_section_pullback (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    base_to_global_sections k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem map_base_global_section (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (base_to_global_sections k p a) =
      base_to_global_sections k (f ≫ p) a := by
  rw [constant_section_pullback, constant_section_pullback, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem base_to_global_sections_neg (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    base_to_global_sections k p (-a) = -base_to_global_sections k p a :=
  map_neg (base_to_global_sections k p) a

theorem scalar_comp_neg (k : Type u) [Field k] (M : ℕ) (a : k) :
    scalar_endomorphism k M a ≫ scalar_endomorphism k M (-a) = 𝟙 (ambient_scheme_1 k M) := by
  have h_loc_4400 : ∀ b : k,
      scalar_endomorphism k M b ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := affine_endomorphism_over_base k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M b)))
          (base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [map_base_global_section, h_loc_4400 b]
  have H0 : (scalar_endomorphism k M a ≫ scalar_endomorphism k M (-a)) ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (ambient_scheme_1 k M) ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, h_loc_4400, h_loc_4400, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M a ≫ scalar_endomorphism k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (ambient_scheme_1 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := affine_chart_left_coord k M a b
      have h2 := affine_chart_left_coord k M (-a) b
      rw [coordinate_eq_app_top] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := affine_chart_translate k M a
      have h2 := affine_chart_translate k M (-a)
      rw [← affine_chart_right_coord k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem neg_comp_scalar (k : Type u) [Field k] (M : ℕ) (a : k) :
    scalar_endomorphism k M (-a) ≫ scalar_endomorphism k M a = 𝟙 (ambient_scheme_1 k M) := by
  have h1 : (scalar_endomorphism k M (-a) ≫ scalar_endomorphism k M a) ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (ambient_scheme_1 k M) ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, affine_endomorphism_over_base, affine_endomorphism_over_base, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M (-a) ≫ scalar_endomorphism k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (ambient_scheme_1 k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := affine_chart_left_coord k M a b
        rwa [coordinate_eq_app_top] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (scalar_endomorphism k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := affine_chart_left_coord k M (-a) b
        rwa [coordinate_eq_app_top] at h
      rw [hg, hf]
    | inr j =>
      rw [← affine_chart_right_coord k M j, affine_chart_translate, map_add,
        affine_chart_translate, map_base_global_section, affine_endomorphism_over_base,
        base_to_global_sections_neg]
      ring
  exact AffineSpace.hom_ext h1 h2

def affine_translation_iso (k : Type u) [Field k] (M : ℕ) (a : k) : ambient_scheme_1 k M ≅ ambient_scheme_1 k M where
  hom := scalar_endomorphism k M a
  inv := scalar_endomorphism k M (-a)
  hom_inv_id := scalar_comp_neg k M a
  inv_hom_id := neg_comp_scalar k M a

@[simp]
theorem scalar_translation_hom (k : Type u) [Field k] (M : ℕ) (a : k) :
    (affine_translation_iso k M a).hom = scalar_endomorphism k M a := rfl

@[simp]
theorem scalar_translation_inv (k : Type u) [Field k] (M : ℕ) (a : k) :
    (affine_translation_iso k M a).inv = scalar_endomorphism k M (-a) := rfl

private theorem exists_affine_closed_immersion (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : affine_space k (ULift.{u, 0} (Fin M)) ⟶ ambient_scheme_1 k M,
      f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          structure_morphism_2 k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ affine_projection_left k M 1 = 𝟙 (affine_space k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (distinguished_global_section k M) =
          base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (structure_morphism_2 k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine affine_morphism_of_local_coordinates _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, projection_comp_structure]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_coord_inl]
      simp
  · simp

def affine_chart_morphism (k : Type u) [Field k] (M : ℕ) (a : k) :
    affine_space k (ULift.{u, 0} (Fin M)) ⟶ ambient_scheme_1 k M :=
  (exists_affine_closed_immersion k M a).choose

@[simp]
theorem affine_section_over_base (k : Type u) [Field k] (M : ℕ) (a : k) :
    affine_chart_morphism k M a ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      structure_morphism_2 k (ULift.{u, 0} (Fin M)) :=
  (exists_affine_closed_immersion k M a).choose_spec.1

theorem affine_chart_structure_morphism_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    affine_chart_morphism k M a ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      structure_morphism_2 k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, affine_section_over_base]

theorem closed_immersion_affine_chart (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (affine_chart_morphism k M a) :=
  (exists_affine_closed_immersion k M a).choose_spec.2.1

instance closed_immersion_affine_chart_1 (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (affine_chart_morphism k M a) :=
  closed_immersion_affine_chart k M a

@[simp]
theorem affine_section_comp_projection (k : Type u) [Field k] (M : ℕ) (a : k) :
    affine_chart_morphism k M a ≫ affine_projection_left k M 1 = 𝟙 (affine_space k (ULift.{u, 0} (Fin M))) :=
  (exists_affine_closed_immersion k M a).choose_spec.2.2.1

@[simp]
theorem affine_chart_projection_left_assoc (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    affine_chart_morphism k M a ≫ affine_projection_left k M 1 ≫ g = g := by
  rw [← Category.assoc, affine_section_comp_projection, Category.id_comp]

theorem pullback_distinguished_section (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M a))) (distinguished_global_section k M) =
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) a :=
  (exists_affine_closed_immersion k M a).choose_spec.2.2.2

def ambient_coordinate_section (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((ambient_scheme_1 k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (distinguished_global_section k M -
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def ambient_coordinate_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (ambient_scheme_1 k M).Opens :=
  (ambient_scheme_1 k M).basicOpen (ambient_coordinate_section k M e i)

abbrev ambient_component_map (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ ambient_scheme_1 k M :=
  ρ i ≫ affine_chart_morphism k M (e i)

def coproduct_affine_map (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ ambient_scheme_1 k M :=
  Sigma.desc fun i => ρ i ≫ affine_chart_morphism k M (e i)

@[simp]
theorem inclusion_coproduct_affine_map (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ coproduct_affine_map k M e A ρ = ρ i ≫ affine_chart_morphism k M (e i) := by
  simp [coproduct_affine_map]

@[simp]
theorem sigma_inclusion_coproduct_affine_map_assoc (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : ambient_scheme_1 k M ⟶ Z) :
    Sigma.ι A i ≫ coproduct_affine_map k M e A ρ ≫ g = ρ i ≫ affine_chart_morphism k M (e i) ≫ g := by
  rw [← Category.assoc, inclusion_coproduct_affine_map, Category.assoc]

private theorem affine_chart_map_global_section (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M a))) (map_global_section k M G) = G := by
  have hp : map_global_section k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (affine_projection_left k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, affine_section_comp_projection,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem affine_chart_base_section (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M a)))
        (base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) x := by
  rw [map_base_global_section, affine_section_over_base]

private def interpolation_section (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((ambient_scheme_1 k M).presheaf.obj (Opposite.op ⊤)) :=
  base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (distinguished_global_section k M -
        base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem chart_indicator_apply (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M (e i))))
        (interpolation_section k M e j) = if j = i then 1 else 0 := by
  have h_loc_4064 : interpolation_section k M e j =
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (distinguished_global_section k M -
            base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [h_loc_4064, map_mul, map_prod]
  simp only [map_sub, affine_chart_base_section, pullback_distinguished_section]
  have height_bound_prod : (∏ l ∈ Finset.univ.erase j,
        (base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) (e i) -
          base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M))) (e l))) =
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [height_bound_prod, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have eva_108 : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ eva_108, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem affine_chart_interpolation (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M (e i))))
        (∑ j : ι, map_global_section k M (G j) * interpolation_section k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, affine_chart_map_global_section,
      chart_indicator_apply k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, chart_indicator_apply k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem coproduct_global_sections_ext (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have wed_100 : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [wed_100 s c, wed_100 t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (wed_100 s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := wed_100 t ⟨0⟩

theorem closed_immersion_affine_family (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (coproduct_affine_map k M e A ρ) := by
  have h_loc_19655 : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((ambient_scheme_1 k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (coproduct_affine_map k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, map_global_section k M (lift_global_section k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          interpolation_section k M e j, ?_⟩
    refine coproduct_global_sections_ext k A
      (Sigma.desc fun j => ρ j ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_coproduct_affine_map, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      affine_chart_interpolation k M e he
        (fun j => lift_global_section k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      app_top_lift_global_section]
  exact IsClosedImmersion.of_surjective_of_isAffine (coproduct_affine_map k M e A ρ) hsurj

theorem coproduct_affine_map_structure (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M))) :
    coproduct_affine_map k M e A ρ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [sigma_inclusion_coproduct_affine_map_assoc, affine_section_over_base, hq i]

private theorem exists_sigma_preimage {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem coproduct_affine_map_apply (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (coproduct_affine_map k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ affine_chart_morphism k M (e j)).base b := by
  show (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ).base b = (ρ j ≫ affine_chart_morphism k M (e j)).base b
  rw [inclusion_coproduct_affine_map]

private theorem affine_chart_indicator (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (affine_chart_morphism k M (e j)))) (ambient_coordinate_section k M e i) =
      base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_loc_20176 : ambient_coordinate_section k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (distinguished_global_section k M -
          base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [h_loc_20176, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, pullback_distinguished_section, map_base_global_section,
    affine_section_over_base]

private theorem component_indicator_pullback (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ affine_chart_morphism k M (e j))))
        (ambient_coordinate_section k M e i) =
      base_to_global_sections k (ρ j ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_chart_indicator,
    map_base_global_section]

private theorem affine_chart_mem_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ affine_chart_morphism k M (e i)).base b ∈ ambient_coordinate_open k M e i := by
  have h_ne_zero_207 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ affine_chart_morphism k M (e i))))
      (ambient_coordinate_section k M e i)) := by
    rw [component_indicator_pullback]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 h_ne_zero_207)
  have h_loc_14542 : (Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj (ambient_coordinate_open k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ affine_chart_morphism k M (e i)))) (ambient_coordinate_section k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj (ambient_coordinate_open k M e i) = ⊤ := by
    rw [h_loc_14542]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj (ambient_coordinate_open k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem affine_chart_not_mem_other_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) (eva_108 : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ affine_chart_morphism k M (e j)).base b ∉ ambient_coordinate_open k M e i := by
  have house_zero_2 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨eva_108, Finset.mem_univ j⟩) (sub_self _)
  have h_loc_14542 : (Opens.map (ρ j ≫ affine_chart_morphism k M (e j)).base).obj (ambient_coordinate_open k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ affine_chart_morphism k M (e j)))) (ambient_coordinate_section k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ affine_chart_morphism k M (e j)).base).obj (ambient_coordinate_open k M e i) = ⊥ := by
    rw [h_loc_14542, component_indicator_pullback, house_zero_2, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have h_loc_11548 : b ∈ (Opens.map (ρ j ≫ affine_chart_morphism k M (e j)).base).obj (ambient_coordinate_open k M e i) :=
    hmem
  rw [hpre] at h_loc_11548
  simp at h_loc_11548

private theorem quasi_compact_coproduct_affine_map (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (coproduct_affine_map k M e A ρ) := by
  have h_loc_23153 : ∀ j, QuasiCompact (ρ j ≫ affine_chart_morphism k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have h_loc_4613 : ⇑(coproduct_affine_map k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ affine_chart_morphism k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := exists_sigma_preimage A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ affine_chart_morphism k M (e j)).base b ∈ V
      rw [← coproduct_affine_map_apply k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (coproduct_affine_map k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [coproduct_affine_map_apply]
      exact hb
  rw [h_loc_4613]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ affine_chart_morphism k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem coproduct_affine_map_restrict (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (ambient_scheme_1 k M).Opens) (hU : U ≤ ambient_coordinate_open k M e i) :
    (Scheme.Hom.ker (coproduct_affine_map k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ affine_chart_morphism k M (e i))).comap U.ι := by
  have : QuasiCompact (coproduct_affine_map k M e A ρ) := quasi_compact_coproduct_affine_map k M e A ρ
  have : QuasiCompact (ρ i ≫ affine_chart_morphism k M (e i)) := inferInstance
  have h_loc_24996 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ affine_chart_morphism k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (coproduct_affine_map k M e A ρ).base).obj U)).base := by
    rw [h_loc_24996, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ affine_chart_morphism k M (e i)).base ⁻¹'
        (U : Set ↥(ambient_scheme_1 k M))) =
      ⇑(coproduct_affine_map k M e A ρ).base ⁻¹' (U : Set ↥(ambient_scheme_1 k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (coproduct_affine_map k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(ambient_scheme_1 k M))
      rw [coproduct_affine_map_apply]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := exists_sigma_preimage A y
      have hb : (ρ j ≫ affine_chart_morphism k M (e j)).base b ∈ (U : Set ↥(ambient_scheme_1 k M)) := by
        have hy' : (coproduct_affine_map k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(ambient_scheme_1 k M)) := hy
        rwa [coproduct_affine_map_apply] at hy'
      rcases eq_or_ne j i with rfl | eva_108
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (affine_chart_not_mem_other_open k M e A ρ i j eva_108 b)
  refine (comap_ker_eq_of_restrict_iso (coproduct_affine_map k M e A ρ) U
      ((ρ i ≫ affine_chart_morphism k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (kernel_comap_open_immersion (ρ i ≫ affine_chart_morphism k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, inclusion_coproduct_affine_map, morphismRestrict_ι]

private theorem affine_chart_eq_inclusion_comp (k : Type u) [Field k] (M : ℕ) (a : k) :
    affine_chart_morphism k M a = sum_left_inclusion k M 1 ≫ scalar_endomorphism k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, affine_endomorphism_over_base, comp_structure_morphism, affine_section_over_base]
  · rintro ⟨b | j⟩
    · have h0 := affine_section_comp_projection k M a
      have h1 := congrArg
        (fun m : affine_space k (ULift.{u, 0} (Fin M)) ⟶
            affine_space k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_coord_inl,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := affine_chart_left_coord k M a b
      rw [coordinate_eq_app_top] at h2
      rw [h2]
      have h3 := left_inclusion_coordinate_1 k M 1 b
      rw [coordinate_eq_app_top] at h3
      rw [h3]
    · rw [← affine_chart_right_coord k M j, pullback_distinguished_section, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, affine_chart_translate, map_add, map_base_global_section,
        comp_structure_morphism]
      have h4 := left_inclusion_right_coord k M 1 (0 : Fin 1)
      rw [coordinate_eq_app_top] at h4
      rw [distinguished_section_eq_right_coord, h4, zero_add]

private theorem relative_dimension_affine_chart (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) σ c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ affine_chart_morphism k M a) (c + 1) := by
  have h1 : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ sum_left_inclusion k M 1) (c + 1) := relative_dimension_condition.affine_relative_dimension eval2_smul_of_is_homogeneous k σ 1 hσ
  have h2 := h1.relative_dimension_comp_iso (affine_translation_iso k M a)
      (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [affine_chart_eq_inclusion_comp, ← Category.assoc]
  exact h2

theorem coproduct_affine_closed_immersion (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (coproduct_affine_map k M e A ρ) (c + 1) := by
  rw [relative_dimension_iff_local_charts]
  intro x
  obtain ⟨i, a, rfl⟩ := exists_sigma_preimage A x
  have h_loc_8839 := relative_dimension_affine_chart eval2_smul_of_is_homogeneous k M c (e i) (ρ i) (h i)
  rw [relative_dimension_iff_local_charts] at h_loc_8839
  obtain ⟨W, hW, q, h_mem_1460, h_arg_11207, h_arg_2912⟩ := h_loc_8839 a
  have : Smooth q := h_mem_1460
  refine ⟨W ⊓ ambient_coordinate_open k M e i, ?_,
    (ambient_scheme_1 k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (coproduct_affine_map k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ ambient_coordinate_open k M e i
    rw [coproduct_affine_map_apply]
    exact ⟨hW, affine_chart_mem_open k M e he A ρ i a⟩
  · rw [Category.assoc, h_arg_11207, ← Category.assoc, Scheme.homOfLE_ι]
  · have h_loc_14642 := coproduct_affine_map_restrict k M e A ρ i (W ⊓ ambient_coordinate_open k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← h_arg_2912, restrict_ideal_sheaf_eq_comap_1, restrict_ideal_sheaf_eq_comap_1,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact h_loc_14642

def coproduct_chart_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (coproduct_affine_map k M e A ρ).base).obj (ambient_coordinate_open k M e i)

private theorem sigma_indicator_pullback (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ)))
        (ambient_coordinate_section k M e i) =
      base_to_global_sections k (ρ j ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_loc_24996 : ambient_coordinate_section k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (distinguished_global_section k M -
          base_to_global_sections k (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [inclusion_coproduct_affine_map, h_loc_24996, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    pullback_distinguished_section, map_base_global_section, map_base_global_section,
    map_base_global_section, affine_section_over_base]

private theorem preimage_slice_self (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ coproduct_affine_map k M e A ρ).base).obj (ambient_coordinate_open k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ coproduct_affine_map k M e A ρ).base).obj (ambient_coordinate_open k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ coproduct_affine_map k M e A ρ))) (ambient_coordinate_section k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, sigma_indicator_pullback k M e A ρ i i]
  have eva_108 : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (base_to_global_sections k (ρ i ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr eva_108)

private theorem preimage_slice_ne (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ).base).obj (ambient_coordinate_open k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ).base).obj (ambient_coordinate_open k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ))) (ambient_coordinate_section k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have house_zero_2 : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, sigma_indicator_pullback k M e A ρ i j, house_zero_2, map_zero]
  simp

private theorem range_sigma_inclusion_slice (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (coproduct_chart_open k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ coproduct_affine_map k M e A ρ).base).obj
        (ambient_coordinate_open k M e i) := by
      rw [preimage_slice_self k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := exists_sigma_preimage A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ coproduct_affine_map k M e A ρ).base).obj
          (ambient_coordinate_open k M e i) := hx
      rw [preimage_slice_ne k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem exists_component_open_iso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(coproduct_chart_open k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (coproduct_chart_open k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := range_sigma_inclusion_slice k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (coproduct_chart_open k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def component_open_iso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(coproduct_chart_open k M e A ρ i) : Scheme.{u}) :=
  (exists_component_open_iso k M e he A ρ i).choose

@[simp]
theorem slice_iso_hom_comp (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    (component_open_iso k M e he A ρ i).hom ≫ (coproduct_chart_open k M e A ρ i).ι = Sigma.ι A i :=
  (exists_component_open_iso k M e he A ρ i).choose_spec

@[simp]
theorem ambient_component_map_assoc (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (component_open_iso k M e he A ρ i).hom ≫ (coproduct_chart_open k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, slice_iso_hom_comp]

abbrev coproduct_affine_embedding (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ affine_space k (ULift.{u, 0} (Fin (M + 1))) :=
  coproduct_affine_map k M e A ρ ≫
    (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem sigma_structure_morphism_compatibility (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M))) :
    coproduct_affine_embedding k M e A ρ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, reindex_comp_structure_morphism]
  exact coproduct_affine_map_structure k M e A ρ q hq

theorem affine_family_embedding_of_injective (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (M + 1))))
      (coproduct_affine_embedding k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (coproduct_affine_map k M e A ρ) := closed_immersion_affine_family k M e he A ρ
  exact (coproduct_affine_closed_immersion eval2_smul_of_is_homogeneous k M c e he A ρ h).relative_dimension_comp_iso
    (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M 1) (Spec (CommRingCat.of k)))
    (structure_morphism_2 k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_comp_structure_morphism k (ulift_fin_sum_equiv.{u} M 1))

end SchemeGeometry_7

end
