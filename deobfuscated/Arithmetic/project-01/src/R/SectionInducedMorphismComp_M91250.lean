import Mathlib
import R.LiftUnique_M92452
import R.ExistsCommonNumberField_M94334
import R.SchemeResolutionProperty_M25534
import R.CoordinateEqAppTop_M08729
import R.RelativeDimensionIffLocalCharts_M59985
import R.SmoothRestriction_M20984
import R.EtaleCoordinateChart_M97060
import R.SchemeHypothesis_M88821
import R.InclusionCompProjectionLeft_M08767
import R.AffineCoordinatePrecomp_M25199
import R.ProjectionCompStructure_M24582
import R.ReindexCompStructureMorphism_M43004
import R.AnalyticAtMatrixOf_M30912
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IntegralLieBracketBasis_M20838
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

abbrev ambient_scheme_1 (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  affine_space k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def distinguished_global_section (k : Type u) [Field k] (M : ℕ) :
    ↑((ambient_scheme_1 k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem distinguished_section_eq_right_coord (k : Type u) [Field k] (M : ℕ) :
    distinguished_global_section k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem affine_chart_right_coord (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    distinguished_global_section k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem distinguished_section_zero_on_left (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ sum_left_inclusion k M 1))) (distinguished_global_section k M) = 0 := by
  have h1 := left_inclusion_right_coord k M 1 (0 : Fin 1)
  rw [coordinate_eq_app_top] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, distinguished_section_eq_right_coord, h1, map_zero]

def map_global_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((ambient_scheme_1 k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (affine_projection_left k M 1))) G

def section_nonvanishing_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ambient_scheme_1 k M).Opens :=
  (ambient_scheme_1 k M).basicOpen (map_global_section k M G)

private theorem is_unit_restrict_basic_open {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem is_unit_section_on_nonvanishing_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (map_global_section k M G)) :=
  is_unit_restrict_basic_open (map_global_section k M G)

def nonvanishing_section_unit (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (is_unit_section_on_nonvanishing_open k M G).unit

@[simp]
theorem is_unit_on_nonvanishing_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (nonvanishing_section_unit k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (map_global_section k M G) :=
  IsUnit.unit_spec _

private theorem projection_left_coord (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ affine_projection_left k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affine_coord_inl]

private theorem exists_nonvanishing_open_map (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶ ambient_scheme_1 k M,
      f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          affine_coordinate_section f ⟨Sum.inl a⟩ = affine_coordinate_section (section_nonvanishing_open k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (distinguished_global_section k M) = s ∧
      f ≫ affine_projection_left k M 1 = (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1 := by
  obtain ⟨f, over_object, h_loc_18213⟩ :
      ∃ f : (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶ ambient_scheme_1 k M,
        f ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  affine_coordinate_section (section_nonvanishing_open k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              affine_coordinate_section (section_nonvanishing_open k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, over_object, ?_, ?_, ?_⟩
  · intro a
    exact (coordinate_eq_app_top f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (h_loc_18213 (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact h_loc_18213 (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ affine_projection_left k M 1) ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)) =
          ((section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1) ≫
            structure_morphism_2 k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, projection_comp_structure, over_object]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (projection_left_coord k M f j).trans
        ((h_loc_18213 (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((coordinate_eq_app_top (section_nonvanishing_open k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (projection_left_coord k M (section_nonvanishing_open k M G).ι j).symm))

def nonvanishing_open_morphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶ ambient_scheme_1 k M :=
  (exists_nonvanishing_open_map k M G s).choose

theorem section_graph_comp_structure (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    nonvanishing_open_morphism k M G s ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_nonvanishing_open_map k M G s).choose_spec.1

theorem affine_section_coordinate_left (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    affine_coordinate_section (nonvanishing_open_morphism k M G s) ⟨Sum.inl a⟩ =
      affine_coordinate_section (section_nonvanishing_open k M G).ι ⟨Sum.inl a⟩ :=
  (exists_nonvanishing_open_map k M G s).choose_spec.2.1 a

theorem nonvanishing_open_map_app_top (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (nonvanishing_open_morphism k M G s))) (distinguished_global_section k M) = s :=
  (exists_nonvanishing_open_map k M G s).choose_spec.2.2.1

@[simp]
theorem section_graph_comp_left (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    nonvanishing_open_morphism k M G s ≫ affine_projection_left k M 1 = (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1 :=
  (exists_nonvanishing_open_map k M G s).choose_spec.2.2.2

@[simp]
theorem nonvanishing_section_projection_assoc (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    nonvanishing_open_morphism k M G s ≫ affine_projection_left k M 1 ≫ g = (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1 ≫ g := by
  rw [← Category.assoc, section_graph_comp_left, Category.assoc]

private theorem projection_mem_basic_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(ambient_scheme_1 k M)) :
    y ∈ section_nonvanishing_open k M G ↔
      (affine_projection_left k M 1).base y ∈ (affine_space k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (ambient_scheme_1 k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (affine_projection_left k M 1) G)))

private theorem exists_nonvanishing_open_map_1 (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶ (↑(section_nonvanishing_open k M G) : Scheme.{u}),
      g ≫ (section_nonvanishing_open k M G).ι = nonvanishing_open_morphism k M G s := by
  have hrange : Set.range (nonvanishing_open_morphism k M G s).base ⊆
      Set.range (section_nonvanishing_open k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (affine_projection_left k M 1).base ((nonvanishing_open_morphism k M G s).base x) =
        (affine_projection_left k M 1).base ((section_nonvanishing_open k M G).ι.base x) :=
      congrArg (fun f : (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶
          affine_space k (ULift.{u, 0} (Fin M)) => f.base x)
        (section_graph_comp_left k M G s)
    have hx : (section_nonvanishing_open k M G).ι.base x ∈ section_nonvanishing_open k M G := by
      have h0 : (section_nonvanishing_open k M G).ι.base x ∈ Set.range (section_nonvanishing_open k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (projection_mem_basic_open k M G ((section_nonvanishing_open k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (projection_mem_basic_open k M G ((nonvanishing_open_morphism k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (section_nonvanishing_open k M G).ι (nonvanishing_open_morphism k M G s) hrange,
    IsOpenImmersion.lift_fac (section_nonvanishing_open k M G).ι (nonvanishing_open_morphism k M G s) hrange⟩

def section_induced_morphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(section_nonvanishing_open k M G) : Scheme.{u}) ⟶ (↑(section_nonvanishing_open k M G) : Scheme.{u}) :=
  (exists_nonvanishing_open_map_1 k M G s).choose

@[simp]
theorem section_induced_morphism_comp (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    section_induced_morphism k M G s ≫ (section_nonvanishing_open k M G).ι = nonvanishing_open_morphism k M G s :=
  (exists_nonvanishing_open_map_1 k M G s).choose_spec

@[simp]
theorem ambient_open_map_comp (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : ambient_scheme_1 k M ⟶ Z) :
    section_induced_morphism k M G s ≫ (section_nonvanishing_open k M G).ι ≫ g = nonvanishing_open_morphism k M G s ≫ g := by
  rw [← Category.assoc, section_induced_morphism_comp]

private theorem surjective_app_top_of_closed_immersion_1 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem exists_global_section_lift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  surjective_app_top_of_closed_immersion_1 ρ F

def lift_global_section (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (exists_global_section_lift k M ρ F).choose

@[simp]
theorem app_top_lift_global_section (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (lift_global_section k M ρ F) = F :=
  (exists_global_section_lift k M ρ F).choose_spec

abbrev ambient_closed_embedding (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ ambient_scheme_1 k M :=
  ρ ≫ sum_left_inclusion k M 1

private theorem map_global_section_eq_pullback (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    map_global_section k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (affine_projection_left k M 1))) G :=
  rfl

private theorem ambient_map_pullback_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (nonvanishing_open_morphism k M G s))) (map_global_section k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (map_global_section k M G) := by
  rw [map_global_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, section_graph_comp_left]

private theorem app_top_section_morphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (section_induced_morphism k M G s))) ((nonvanishing_section_unit k M G).val) =
      (nonvanishing_section_unit k M G).val := by
  rw [is_unit_on_nonvanishing_open, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, section_induced_morphism_comp,
    ambient_map_pullback_section]

private theorem open_map_pullback_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (section_induced_morphism k M G s))) (((nonvanishing_section_unit k M G)⁻¹).val) =
      ((nonvanishing_section_unit k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (section_induced_morphism k M G s)))
      (((nonvanishing_section_unit k M G)⁻¹).val) * (nonvanishing_section_unit k M G).val = 1 := by
    rw [← app_top_section_morphism k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem nonvanishing_section_identity (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (section_induced_morphism k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M)) :
    section_induced_morphism k M G s ≫ section_induced_morphism k M G t = 𝟙 _ := by
  rw [← cancel_mono (section_nonvanishing_open k M G).ι, Category.assoc, section_induced_morphism_comp, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (section_induced_morphism k M G s ≫ nonvanishing_open_morphism k M G t) ≫
        structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, section_graph_comp_structure, ← Category.assoc, section_induced_morphism_comp,
        section_graph_comp_structure]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← coordinate_eq_app_top (nonvanishing_open_morphism k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        affine_section_coordinate_left,
        coordinate_eq_app_top (section_nonvanishing_open k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, section_induced_morphism_comp,
        ← coordinate_eq_app_top (nonvanishing_open_morphism k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        affine_section_coordinate_left,
        coordinate_eq_app_top (section_nonvanishing_open k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← affine_chart_right_coord k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        nonvanishing_open_map_app_top, ht]

private theorem distinguished_section_translation (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (section_induced_morphism k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M) +
        ((nonvanishing_section_unit k M G)⁻¹).val)) := by
  refine ⟨⟨section_induced_morphism k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M) -
        ((nonvanishing_section_unit k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply nonvanishing_section_identity
    rw [map_sub, open_map_pullback_section, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, section_induced_morphism_comp, nonvanishing_open_map_app_top]
    ring
  · apply nonvanishing_section_identity
    rw [map_add, open_map_pullback_section, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, section_induced_morphism_comp, nonvanishing_open_map_app_top]
    ring

private theorem section_morphism_preimage_open (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ sum_left_inclusion k M 1).base).obj (section_nonvanishing_open k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(section_nonvanishing_open k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
          (distinguished_global_section k M * map_global_section k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) := by
    have co_mul_vec_eq_map_of_real_mul_vec : IsClosedImmersion (ρ ≫ sum_left_inclusion k M 1) := inferInstance
    infer_instance
  have hiso := distinguished_section_translation k M G
  refine ⟨((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫
      section_induced_morphism k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι))
        (distinguished_global_section k M) + ((nonvanishing_section_unit k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, ambient_open_map_comp, section_graph_comp_left, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, inclusion_comp_projection_left,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact distinguished_section_zero_on_left k M _
    rw [Category.assoc, section_induced_morphism_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      nonvanishing_open_map_app_top, ambient_map_pullback_section, ← is_unit_on_nonvanishing_open, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem exists_basic_open_lift (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(section_nonvanishing_open k M (lift_global_section k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι ≫ affine_projection_left k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι)))
          (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F)) = 1 := by
  refine section_morphism_preimage_open k M ρ (lift_global_section k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ sum_left_inclusion k M 1)))
      (map_global_section k M (lift_global_section k M ρ F)) = F := by
    rw [map_global_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      inclusion_comp_projection_left, Category.comp_id, app_top_lift_global_section]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ sum_left_inclusion k M 1)
      (map_global_section k M (lift_global_section k M ρ F))).symm

def basic_open_lift_morphism (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(section_nonvanishing_open k M (lift_global_section k M ρ F)) : Scheme.{u}) :=
  (exists_basic_open_lift k M ρ F).choose

theorem closed_immersion_section_graph_1 (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_lift_morphism k M ρ F) :=
  (exists_basic_open_lift k M ρ F).choose_spec.1

instance closed_immersion_section_graph (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_lift_morphism k M ρ F) :=
  closed_immersion_section_graph_1 k M ρ F

theorem graph_projection_left (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    basic_open_lift_morphism k M ρ F ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι ≫ affine_projection_left k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (exists_basic_open_lift k M ρ F).choose_spec.2.1

def basic_open_to_ambient (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ ambient_scheme_1 k M :=
  basic_open_lift_morphism k M ρ F ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι

theorem graph_pullback_section (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_ambient k M ρ F)))
        (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F)) = 1 :=
  (exists_basic_open_lift k M ρ F).choose_spec.2.2

private theorem is_unit_of_not_unit_mul_sub_one {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem not_is_unit_map_zero {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem closed_image_subset_of_range {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, h_le_1179⟩ := hg.isClosed_iff.1 hC
  have h_loc_2541 : g '' C = D ∩ Set.range g := by
    rw [← h_le_1179, Set.image_preimage_eq_inter_range]
  have h_loc_5482 : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, h_loc_2541]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, h_loc_2541]
      exact ⟨hx.1, h2 hx.2⟩
  rw [h_loc_5482]
  exact hD.inter hW

theorem closed_immersion_open_graph (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_to_ambient k M ρ F) := by
  have hpre : IsPreimmersion (basic_open_to_ambient k M ρ F) := by
    show IsPreimmersion (basic_open_lift_morphism k M ρ F ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_ambient k M ρ F)))
      (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, graph_pullback_section, sub_self]
  have hind : Topology.IsInducing (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι.base :=
    (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (basic_open_lift_morphism k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (basic_open_lift_morphism k M ρ F)).isClosed_range
  have heq : Set.range (basic_open_to_ambient k M ρ F).base =
      (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι.base '' Set.range (basic_open_lift_morphism k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(basic_open_lift_morphism k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((ambient_scheme_1 k M).basicOpen
      (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1) : (ambient_scheme_1 k M).Opens) :
        Set ↥(ambient_scheme_1 k M))ᶜ) :=
    ((ambient_scheme_1 k M).basicOpen
      (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (basic_open_to_ambient k M ρ F).base ⊆
      ((((ambient_scheme_1 k M).basicOpen
        (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1) : (ambient_scheme_1 k M).Opens) :
          Set ↥(ambient_scheme_1 k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (basic_open_to_ambient k M ρ F) ⁻¹ᵁ ((ambient_scheme_1 k M).basicOpen
        (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_ambient k M ρ F)))
          (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact not_is_unit_map_zero _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((ambient_scheme_1 k M).basicOpen
      (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1) : (ambient_scheme_1 k M).Opens) :
        Set ↥(ambient_scheme_1 k M))ᶜ) ⊆ Set.range (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (ambient_scheme_1 k M).basicOpen
        (distinguished_global_section k M * map_global_section k M (lift_global_section k M ρ F) - 1) := hx
    rw [(ambient_scheme_1 k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (ambient_scheme_1 k M).basicOpen (map_global_section k M (lift_global_section k M ρ F)) := by
      rw [(ambient_scheme_1 k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact is_unit_of_not_unit_mul_sub_one _ (distinguished_global_section k M)
        (map_global_section k M (lift_global_section k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact closed_image_subset_of_range _ hind _ _ heq hC _ hW h1 h2

instance closed_immersion_ambient_graph (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_to_ambient k M ρ F) :=
  closed_immersion_open_graph k M ρ F

theorem affine_chart_relative_dimension (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)) = p) :
    basic_open_to_ambient k M ρ F ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := graph_projection_left k M ρ F
  have h2 : basic_open_lift_morphism k M ρ F ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι ≫ affine_projection_left k M 1 ≫
        structure_morphism_2 k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((section_nonvanishing_open k M (lift_global_section k M ρ F)).ι) (affine_projection_left k M 1),
      ← Category.assoc (basic_open_lift_morphism k M ρ F), h1, Category.assoc]
  show (basic_open_lift_morphism k M ρ F ≫ (section_nonvanishing_open k M (lift_global_section k M ρ F)).ι) ≫
      structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← projection_comp_structure k M 1, h2, hp]

private theorem relative_dimension_of_open_restriction {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (h_arg_4522 : IsClosedImmersion (g ≫ O.ι))
    (h : relative_dimension_condition (O.ι ≫ s) g c) :
    relative_dimension_condition s (g ≫ O.ι) c := by
  have := hcg
  have := h_arg_4522
  rw [relative_dimension_iff_local_charts]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, h_loc_13933⟩ := (relative_dimension_iff_local_charts (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, h_arg_14751, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := h_arg_14751
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [restrict_ideal_sheaf_eq_comap_1] at h_loc_13933
    rw [restrict_ideal_sheaf_eq_comap_1, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, comap_kernel_comp_open_immersion g O.ι, h_loc_13933,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def restrict_nonvanishing_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(section_nonvanishing_open k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M) +
    ((nonvanishing_section_unit k M G)⁻¹).val

private theorem distinguished_section_add_inverse (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    restrict_nonvanishing_section k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (section_nonvanishing_open k M G).ι)) (distinguished_global_section k M) +
        ((nonvanishing_section_unit k M G)⁻¹).val :=
  rfl

private theorem is_iso_section_induced_morphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (section_induced_morphism k M G (restrict_nonvanishing_section k M G)) :=
  distinguished_section_translation k M G

private theorem section_induced_open_restriction (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ sum_left_inclusion k M 1).base).obj (section_nonvanishing_open k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(section_nonvanishing_open k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (h_arg_4262 : IsClosedImmersion (e ≫ (section_nonvanishing_open k M G).ι))
    (h_loc_10773 : e ≫ (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
      (distinguished_global_section k M * map_global_section k M G) = 1)
    (h : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) ρ c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (section_nonvanishing_open k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (section_induced_morphism k M G (restrict_nonvanishing_section k M G)) := is_iso_section_induced_morphism k M G
  have hE : ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫
      (asIso (section_induced_morphism k M G (restrict_nonvanishing_section k M G))).hom = e := by
    show ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫ section_induced_morphism k M G (restrict_nonvanishing_section k M G) = e
    rw [← cancel_mono (section_nonvanishing_open k M G).ι, Category.assoc, section_induced_morphism_comp]
    have h_loc_15186 : (e ≫ (section_nonvanishing_open k M G).ι) ≫
          structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫
            nonvanishing_open_morphism k M G (restrict_nonvanishing_section k M G)) ≫
          structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, section_graph_comp_structure,
        ← Category.assoc ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G), morphismRestrict_ι,
        ← projection_comp_structure k M 1, ← Category.assoc (section_nonvanishing_open k M G).ι, ← Category.assoc e, h_loc_10773]
      simp only [Category.assoc]
      rw [sum_left_inclusion_fst_assoc]
    refine AffineSpace.hom_ext ?_ ?_
    · exact h_loc_15186.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← affine_coord_inl k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫
                nonvanishing_open_morphism k M G (restrict_nonvanishing_section k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (section_nonvanishing_open k M G).ι ≫ affine_projection_left k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [h_loc_10773, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordinate_eq_app_top (nonvanishing_open_morphism k M G (restrict_nonvanishing_section k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            affine_section_coordinate_left, coordinate_eq_app_top, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordinate_eq_app_top (sum_left_inclusion k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            left_inclusion_coordinate_1]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
              (distinguished_global_section k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
              (map_global_section k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (section_nonvanishing_open k M G).ι)))
              (map_global_section k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G))) ((nonvanishing_section_unit k M G).val) := by
          rw [is_unit_on_nonvanishing_open, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, map_global_section_eq_pullback, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, inclusion_comp_projection_left,
            Category.comp_id, h_loc_10773]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G))) (((nonvanishing_section_unit k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G))) ((nonvanishing_section_unit k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have h_inj_100 : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) ≫
                nonvanishing_open_morphism k M G (restrict_nonvanishing_section k M G)))) (distinguished_global_section k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G))) (((nonvanishing_section_unit k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, nonvanishing_open_map_app_top,
            distinguished_section_add_inverse, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, distinguished_section_zero_on_left, zero_add]
        rw [hX] at hu
        rw [← affine_chart_right_coord k M b, h_inj_100]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ sum_left_inclusion k M 1) (c + 1) := relative_dimension_condition.affine_relative_dimension eval2_smul_of_is_homogeneous k ρ 1 h
  have H2 := H1.relative_dimension_restrict (section_nonvanishing_open k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ sum_left_inclusion k M 1) (section_nonvanishing_open k M G)
      ((Opens.map (ρ ≫ sum_left_inclusion k M 1).base).obj (section_nonvanishing_open k M G)) le_rfl =
      ((ρ ≫ sum_left_inclusion k M 1) ∣_ section_nonvanishing_open k M G) := by
    rw [← cancel_mono (section_nonvanishing_open k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (section_induced_morphism k M G (restrict_nonvanishing_section k M G))).hom ≫
        ((section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show section_induced_morphism k M G (restrict_nonvanishing_section k M G) ≫
        ((section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [ambient_open_map_comp, section_graph_comp_structure]
  have binary_cubic_covariant := H2.relative_dimension_comp_iso (asIso (section_induced_morphism k M G (restrict_nonvanishing_section k M G)))
    ((section_nonvanishing_open k M G).ι ≫ structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at binary_cubic_covariant
  exact relative_dimension_of_open_restriction (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (section_nonvanishing_open k M G) e hce h_arg_4262 binary_cubic_covariant

theorem affine_space_dimension_bound (eval2_smul_of_is_homogeneous : scheme_hypothesis.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M))) ρ c) :
    relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin (M + 1))))
      (basic_open_to_ambient k M ρ F ≫
        (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ sum_left_inclusion k M 1)))
      (map_global_section k M (lift_global_section k M ρ F)) = F := by
    rw [map_global_section_eq_pullback, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      inclusion_comp_projection_left, Category.comp_id, app_top_lift_global_section]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ sum_left_inclusion k M 1).base).obj (section_nonvanishing_open k M (lift_global_section k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ sum_left_inclusion k M 1)
        (map_global_section k M (lift_global_section k M ρ F))).symm
  have key : relative_dimension_condition (structure_morphism_2 k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (basic_open_to_ambient k M ρ F) (c + 1) :=
    section_induced_open_restriction eval2_smul_of_is_homogeneous k M c ρ (lift_global_section k M ρ F) (A.basicOpen F) hV
      (basic_open_lift_morphism k M ρ F)
      (closed_immersion_section_graph_1 k M ρ F) (closed_immersion_open_graph k M ρ F)
      (graph_projection_left k M ρ F) (graph_pullback_section k M ρ F) h
  exact key.relative_dimension_comp_iso (affine_space_reindex_iso (ulift_fin_sum_equiv.{u} M 1) (Spec (CommRingCat.of k)))
    (structure_morphism_2 k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_comp_structure_morphism k (ulift_fin_sum_equiv.{u} M 1))

end SchemeGeometry_7

end
