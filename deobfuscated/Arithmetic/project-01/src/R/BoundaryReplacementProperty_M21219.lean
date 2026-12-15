import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.TransitionIsBlowup_M98547
import R.QuasiCompactIdealInclusion_M43716
import R.IdealSheafPullbackEqComap_M66304
import R.MemSupportComapOfMemSupport_M17658
import R.StableUnderBaseChangedEndomorphism_M91027
import R.BoundaryStepMapEqComp_M40691
import R.BoundaryOpennessCriterion_M48496
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.IdealSheafImageEqKer_M03029
import R.MapComapId_M88980
import R.BoundaryResolutionKernel_M20737
import R.CubicSplittingHeightTransfer_M17238
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

private theorem boundary_tower_stage {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : SchemeTowerOver X) (h : d.SchemeTowerIdealConditions p I m E) (n : ℕ) :
    ((d.ideal_sheaf_tower_of_centers p I m E h).boundary_tower_of_maximal).structure_morphism_to_spec n = d.proj n :=
  SchemeTowerOver.structure_morphism_eq_proj d n

private theorem tower_center_component_condition {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : SchemeTowerOver S) (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u})
    (center_eq_comap_1 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    tower_of_center_compatibility ι d hres hno center_eq_comap_1 n ≫ (lift_closed_immersion_tower ι d hres hno center_eq_comap_1).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (lift_closed_immersion_tower ι d hres hno center_eq_comap_1).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (closed_immersion_center_compatibility ι d hres hno center_eq_comap_1)
    rw [SchemeTowerOver.proj_zero_1, SchemeTowerOver.proj_zero_1, component_kernel_comap, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [SchemeTowerOver.proj_succ, SchemeTowerOver.proj_succ, ← Category.assoc,
      tower_component_kernel_comap ι d hres hno center_eq_comap_1 m, Category.assoc, ih, ← Category.assoc]

theorem boundary_replacement_property
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).proj t =
      (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := tower_center_component_condition (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr t
  have hconv : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).proj t
      = (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.proj t :=
    IdealSheafTowerWithProjections.ideal_tower_proj (IdealSheafTowerWithProjections.compatible_tower_of_centers s) t
  rw [hconv]
  exact h

theorem boundary_tower_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    IdealBoundarySequence.boundary_structure_morphism s t =
      boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t ≫
        IdealBoundarySequence.boundary_structure_morphism (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1) t := by
  have abv_100 := boundary_replacement_property hres hno T j hj
    (distinguished_ideal T) (boundary_ideals T) s hpr t
  rw [IdealSheafTowerWithProjections.center_tower_projection] at abv_100
  have hB : (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).structure_morphism_to_spec t =
      (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).proj t :=
    boundary_tower_stage _ uniform_intermediate_valuation_condition_1 t
  have h_loc_4400 : IdealBoundarySequence.boundary_structure_morphism (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1) t =
      (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).proj t ≫ T.structure_morphism_to_spec := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact congrArg (fun f => f ≫ T.structure_morphism_to_spec) hB
  have e1 : boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t ≫
        ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).proj t ≫ T.structure_morphism_to_spec)
      = (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).proj t) ≫
            T.structure_morphism_to_spec := (Category.assoc _ _ _).symm
  have e2 : (boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).proj t) ≫ T.structure_morphism_to_spec
      = (s.structure_morphism_to_spec t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec :=
    congrArg (fun f => f ≫ T.structure_morphism_to_spec) abv_100
  have spe_100 : (s.structure_morphism_to_spec t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec
      = s.structure_morphism_to_spec t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    Category.assoc _ _ _
  rw [h_loc_4400, IdealBoundarySequence.boundary_structure_map_eq]
  exact ((e1.trans e2).trans spe_100).symm

theorem fixed_boundary_tower_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    IdealBoundarySequence.boundary_structure_morphism s t =
      boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
        IdealBoundarySequence.boundary_structure_morphism (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) (t + 1) := by
  have abv_100 := boundary_replacement_property hres hno T j hj
    (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t
  rw [IdealSheafTowerWithProjections.center_tower_projection] at abv_100
  have hA : (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).structure_morphism_to_spec (t + 1) =
      (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr)).proj (t + 1) :=
    boundary_tower_stage _ uniform_intermediate_valuation_condition_1 (t + 1)
  have hB : (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).structure_morphism_to_spec (t + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t :=
    hA.trans (SchemeTowerOver.extend_tower_proj_succ_1 (boundary_ideal_sheaf T j hj) hb
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr) t)
  have h_loc_4400 : IdealBoundarySequence.boundary_structure_morphism (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) (t + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t ≫
        T.structure_morphism_to_spec := by
    rw [IdealBoundarySequence.boundary_structure_map_eq]
    exact congrArg (fun f => f ≫ T.structure_morphism_to_spec) hB
  have e1 : boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
        ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t ≫
          T.structure_morphism_to_spec)
      = (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t) ≫
            T.structure_morphism_to_spec := (Category.assoc _ _ _).symm
  have e2 : (boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t ≫
          (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).proj t) ≫
            T.structure_morphism_to_spec
      = (s.structure_morphism_to_spec t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec :=
    congrArg (fun f => f ≫ T.structure_morphism_to_spec) abv_100
  have spe_100 : (s.structure_morphism_to_spec t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.structure_morphism_to_spec
      = s.structure_morphism_to_spec t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) :=
    Category.assoc _ _ _
  rw [h_loc_4400, IdealBoundarySequence.boundary_structure_map_eq]
  exact ((e1.trans e2).trans spe_100).symm

private def boundary_locus {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem support_subset_other_boundary_locus {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ boundary_locus L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem exists_other_support_index {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ boundary_locus L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem is_closed_prop_union {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem is_closed_other_supports {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (boundary_locus L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact is_closed_prop_union ((L.get i).support).2

private theorem comp_apply_eq_of_comm_sq {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem mem_product_extension_locus {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : IdealBoundarySequence p I m E) (t : ℕ) (x : ↥(s.extend_by_product t)) :
    x ∈ IdealBoundarySequence.product_extension_locus s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.extend_by_product t))) := by
  constructor
  · intro hx
    unfold IdealBoundarySequence.product_extension_locus at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold IdealBoundarySequence.product_extension_locus
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem boundary_stage_locus_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : IdealBoundarySequence p I m E) (j t : ℕ) :
    IdealBoundarySequence.boundary_stage_locus S j t = boundary_locus (S.boundary t) j := rfl

private theorem support_subset_other_supports_append {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ boundary_locus (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := support_subset_other_boundary_locus (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem last_support_subset_other_supports {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ boundary_locus (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := support_subset_other_boundary_locus (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem replace_boundary_tower_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  closed_immersion_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr

private theorem boundary_resolution_step_exists (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0 ≫
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := boundary_replacement_property hres hno T j hj I₀ E₀ s hpr 0
  rw [IdealSheafTowerWithProjections.center_tower_projection, IdealBoundarySequence.structure_morphism_zero,
    SchemeTowerOver.proj_zero_1] at h
  exact h

private theorem boundary_resolution_step_compatibility (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := closed_immersion_boundary_step hres hno T j hj I₀ E₀ s hpr t
  rw [boundary_resolution_of_noetherian]
  exact comap_pushforward_closed (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem boundary_step_factorization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.extend_by_product t))) := by
  ext x
  have h : x ∈ (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.mem_support_comap_of_mem_support ..
  rw [boundary_resolution_step_compatibility] at h
  exact h.symm

private theorem noetherian_boundary_subscheme (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact noetherian_of_quasi_compact_locally_finite_type (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem noetherian_replaced_boundary_stage (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.extend_by_product i) :=
  @noetherian_extend_by_product _ s.toBlowupSequence_1 (noetherian_boundary_subscheme T j hj) i hi

private theorem replace_boundary_sequence (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (h_le_5530 : j < E₀.length) :
    ∀ t, t ≤ s.length →
      IdealBoundarySequence.product_extension_locus s t ⊆
        ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (mem_product_extension_locus s 0 x).1 hx
      rw [IdealBoundarySequence.boundary_zero] at hD
      obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD
      have h_loc_4096 : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := h_loc_8654
      obtain ⟨D₁, h_le_6526, rfl⟩ := List.mem_map.1 h_loc_4096
      have h_mem_437 : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take h_le_6526
      obtain ⟨i, hi, hij, h_loc_13102⟩ := List.mem_eraseIdx_iff_getElem.1 h_mem_437
      subst h_loc_13102
      have hlen0 : i < ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0).length := by
        rw [SchemeTowerOver.length_transform_ideal_list]
        omega
      have h_loc_11332 : ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [SchemeTowerOver.transform_list_zero]
      have h_mem_2540 : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have h_mem_1612 := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h_mem_2540
      have h_mem_378 := Scheme.IdealSheafData.mem_support_comap_of_mem_support.mp h_mem_1612
      have hlo_102 := comp_apply_eq_of_comm_sq (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0)
        (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (boundary_resolution_step_exists hres hno T j hj I₀ E₀ s hpr) x
      have h_loc_21522 : ⇑(resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [hlo_102]
        exact h_mem_378
      show ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr 0) x ∈
        boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ 0) j
      refine support_subset_other_boundary_locus _ j i hlen0 hij ?_
      rw [h_loc_11332]
      exact Scheme.IdealSheafData.mem_support_comap_of_mem_support.mpr h_loc_21522
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.extend_by_product (n + 1)) :=
        noetherian_replaced_boundary_stage T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        boundary_replacement_tower hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have h_loc_22978 : ∀ y : ↥(s.extend_by_product (n + 1)),
          ⇑((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr n) (⇑(s.transition_map n) y) := by
        intro y
        exact comp_apply_eq_of_comm_sq _ _ _ _
          (boundary_step_map_eq_comp hres hno T j hj I₀ E₀ s hpr n) y
      have h_exists_50 := boundary_step_factorization hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (mem_product_extension_locus s (n + 1) x).1 hx
      rw [IdealBoundarySequence.local_index_lt s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, h_loc_8654, rfl⟩ := List.mem_map.1 hD'
        have h_loc_16356 : IsClosed (⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (n + 1)) j) :=
          (is_closed_other_supports _ _).preimage
            (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [support_transform_eq_closure (s.transition_map n) (s.center n) D₀] at hxD
        refine h_loc_16356.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.transition_map n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 hy.1
        have hy2 : ⇑(s.transition_map n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).2 hcon)
        have h_loc_14317 := ihn ((mem_product_extension_locus s n _).2 ⟨D₀, h_loc_8654, hy1⟩)
        have h_mem_563 : ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr n) (⇑(s.transition_map n) y)
            ∈ boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n) j := h_loc_14317
        obtain ⟨i, hi, hij, hmem⟩ :=
          exists_other_support_index ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n) j h_mem_563
        have h_mem_249 : ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr n) (⇑(s.transition_map n) y)
            ∉ ((((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 h_exists_50 (⇑(s.transition_map n) y)).1 hcon)
        have exists_square_parameter_configuration : ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
                ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n)
                (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n)[i]'hi)).support : Set _) := by
          rw [support_transform_eq_closure]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).2 ?_
            rw [h_loc_22978 y]
            exact hmem
          · intro hcon
            have h_le_4739 := (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 hcon
            rw [h_loc_22978 y] at h_le_4739
            exact h_mem_249 h_le_4739
        have hlen : i < (List.map
            (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n))
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
                ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n))
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n))[i]'hlen
            = transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
                ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n)
                (((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n)[i]'hi) := by
          simp
        have hfin := support_subset_other_supports_append
          (List.map (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n))
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n))
          [pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (n + 1)) j
        rw [SchemeTowerOver.boundary_succ]
        exact hfin exists_square_parameter_configuration
      · have h_loc_18705 : D = pullback_ideal_sheaf (s.transition_map n) (s.center n) := by
          simpa using hD'
        subst h_loc_18705
        rw [ideal_sheaf_pullback_eq_comap] at hxD
        have h_mem_1651 : ⇑(s.transition_map n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).1 hxD
        have h_lt_1348 : j < (List.map
            (transform_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n))
            ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ n)).length := by
          rw [List.length_map, SchemeTowerOver.length_transform_ideal_list]
          omega
        have hmem : ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((pullback_ideal_sheaf ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).map n)
              ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [ideal_sheaf_pullback_eq_comap]
          refine (Scheme.IdealSheafData.mem_support_comap_of_mem_support ..).2 ?_
          rw [h_loc_22978 x]
          exact (Set.ext_iff.1 h_exists_50 (⇑(s.transition_map n) x)).2 h_mem_1651
        show ⇑(boundary_resolution_step hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          boundary_locus ((resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).transform_ideal_list_2 E₀ (n + 1)) j
        rw [SchemeTowerOver.boundary_succ]
        exact last_support_subset_other_supports _ _ j h_lt_1348 hmem

private theorem admissible_compatible_center_tower (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary t =
      (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).transform_ideal_list_2 T.boundary t :=
  SchemeTowerOver.tower_of_centers_boundary _ _ _ _ _ uniform_intermediate_valuation_condition_1 t

private theorem boundary_stage_specialization_3 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary t =
      (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr)).transform_ideal_list_2 T.boundary t :=
  SchemeTowerOver.tower_of_centers_boundary _ _ _ _ _ uniform_intermediate_valuation_condition_1 t

private theorem boundary_stage_resolution (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (t : ℕ) :
    (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
          (boundary_at_index T j hj) s hpr)).transform_ideal_list_2 T.boundary (t + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj)
        (boundary_at_index T j hj) s hpr).transform_ideal_list_2 (boundary_at_index T j hj) t := by
  induction t with
  | zero =>
      rw [boundary_identity_condition, SchemeTowerOver.transform_list_zero]
  | succ m ih =>
      rw [SchemeTowerOver.boundary_succ, ih, SchemeTowerOver.boundary_succ, SchemeTowerOver.extend_tower_map_succ,
        SchemeTowerOver.extend_center_succ]
      rfl

theorem resolve_boundary_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    IdealBoundarySequence.product_extension_locus s t ⊆
      ⇑(boundary_resolution_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr t) ⁻¹'
        IdealBoundarySequence.boundary_stage_locus (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1) j t := by
  have h_loc_12512 : boundary_ideals T = T.boundary := by simp [boundary_ideals_eq]
  have h_le_5530 : j < (boundary_ideals T).length := by
    rw [h_loc_12512]
    exact hj
  have h_loc_3471 := replace_boundary_sequence hres hno T j hj (distinguished_ideal T) (boundary_ideals T)
    s hpr h_le_5530 t (le_of_lt ht)
  have h1 : (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary t =
      (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).transform_ideal_list_2
        (boundary_ideals T) t := by
    rw [admissible_compatible_center_tower]
    exact congrArg
      (fun E => (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).transform_ideal_list_2 E t)
      h_loc_12512.symm
  have h_loc_4613 : IdealBoundarySequence.boundary_stage_locus (boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1) j t
      = boundary_locus ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).transform_ideal_list_2
          (boundary_ideals T) t) j :=
    (boundary_stage_locus_eq _ j t).trans (congrArg (fun L => boundary_locus L j) h1)
  rw [h_loc_4613]
  exact h_loc_3471

theorem resolve_fixed_boundary_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    IdealBoundarySequence.product_extension_locus s t ⊆
      ⇑(boundary_resolution_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr t) ⁻¹'
        IdealBoundarySequence.boundary_stage_locus (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) j (t + 1) := by
  have h_le_5530 : j < (boundary_at_index T j hj).length := by
    show j < (List.map (transform_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [pullback_ideal_sheaf (𝟙 T.scheme) (boundary_ideal_sheaf T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have h_loc_3471 := replace_boundary_sequence hres hno T j hj (boundary_ideal T j hj)
    (boundary_at_index T j hj) s hpr h_le_5530 t (le_of_lt ht)
  have h1 : (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary (t + 1) =
      (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr).transform_ideal_list_2
        (boundary_at_index T j hj) t := by
    rw [boundary_stage_specialization_3, boundary_stage_resolution]
  have h_loc_4613 : IdealBoundarySequence.boundary_stage_locus (boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1) j (t + 1)
      = boundary_locus ((resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)
          s hpr).transform_ideal_list_2 (boundary_at_index T j hj) t) j :=
    (boundary_stage_locus_eq _ j (t + 1)).trans (congrArg (fun L => boundary_locus L j) h1)
  rw [h_loc_4613]
  exact h_loc_3471

end SchemeGeometry

end SchemeGeometry_7

end
