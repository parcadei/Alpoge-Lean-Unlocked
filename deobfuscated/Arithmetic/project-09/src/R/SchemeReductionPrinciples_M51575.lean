import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryIdealsEq_M76172
import R.SmoothPushforward_M01475
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

noncomputable abbrev boundary_stage_1 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    SchemeOverField.{u} :=
  replace_boundary_data T j hj (distinguished_ideal T) (boundary_ideals T)

noncomputable abbrev boundary_stage (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    SchemeOverField.{u} :=
  replace_boundary_data T j hj (boundary_ideal T j hj) (boundary_at_index T j hj)

theorem scheme_noetherian (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.is_noetherian_of_ideal_morphism

noncomputable def resolve_boundary_step (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    SchemeTowerOver T.scheme :=
  lift_closed_immersion_tower (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr

noncomputable def boundary_resolution_step (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (n : ℕ) :
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.obj n ⟶
      (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).obj n :=
  tower_of_center_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr n

theorem boundary_resolution_of_noetherian (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (n : ℕ) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).center n =
      ideal_sheaf_image_1 (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact center_component_compatibility (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr n

theorem boundary_replacement_resolution
    (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundary_resolution_step hres hno T j hj I₀ E₀ s hpr n) := by
  exact closed_immersion_tower_centers (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr n

theorem replace_boundary_sequence_1 (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    (resolve_boundary_step hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact closed_immersion_center_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres hno hpr

end SchemeGeometry

structure SchemeReductionPrinciples (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) : Prop where
  exists_boundary_ideal : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → T.admissible_scheme_with_ideal →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemeGeometry.boundary_ideal_sheaf T j hj ^ T.mult * J = T.ideal
  normalized_basis_local_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary
  normalized_basis_ideal_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary
  identity_boundary_condition : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)
  boundary_step_spec : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    (order_at_least_locus T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).dim < T.dim
  normalized_gap_reduction : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing
  normalized_gap_basis_criterion_1 : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ → (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing
  normalized_basis_chart_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).obj i),
          ideal_order_at ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  normalized_basis_boundary_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).obj i),
          ideal_order_at ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
            (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  boundary_specialization_of_resolution : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        order_at_least_locus (s.ideal s.length) T.mult = (∅ : Set ↥(s.extend_by_product s.length)) →
        (order_at_least_locus ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (SchemeGeometry.boundary_resolution_step hres hno T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr
                s.length)).support :
              Set ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                (SchemeGeometry.boundary_ideals T) s hpr).obj s.length))) = ∅
  boundary_identity_of_resolution : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower),
        order_at_least_locus (s.ideal s.length) T.mult = (∅ : Set ↥(s.extend_by_product s.length)) →
        (order_at_least_locus ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                  (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (SchemeGeometry.boundary_resolution_step hres hno T j hj
                (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr
                s.length)).support :
              Set ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr).obj s.length))) = ∅
  order_bound_eq : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → 1 ≤ T.mult → ∀ s : T.UltrafilterSpecialization,
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower
  boundary_substitution_of_mult_one : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower)
        (hc' : d'.admissible_scheme_tower),
        compatible_blowup_sequences ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
        compatible_blowup_sequences φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
          (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  scheme_morphism_compatibility : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower)
        (hc' : d'.admissible_scheme_tower),
        scheme_data_compatible ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
        scheme_data_compatible φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
          (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  normalized_basis_order_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ → (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower T.ideal T.mult i).comap
            (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr i) = s.ideal i
  normalized_basis_global_condition : ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
    T.finite_type_ideal_condition hV.membership_eq → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
      ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
      (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
        (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) (i : ℕ),
        i ≤ s.length →
        ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
              (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower T.ideal T.mult
              (i + 1)).comap
            (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr i) = s.ideal i
  of_normalized_gap_basis : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length),
      SchemeGeometry.boundary_ideal_sheaf (T.stable_under_base_changed_endomorphism L f) j hj' =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap
          (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  normalized_gap_condition_2 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structure_morphism_to_spec = q →
      (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullback_scheme_data Y q h).boundary.length),
      SchemeGeometry.boundary_ideal_sheaf (T.pullback_scheme_data Y q h) j hj' =
        (SchemeGeometry.boundary_ideal_sheaf T j hj).comap h
  boundary_ideal_sheaf_eq_top_of_mult_eq_one : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structure_morphism_to_spec) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).theta_value_entry_nonvanishing →
      T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤
  is_open_boundary_component_order_locus : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' order_at_least_locus T.ideal T.mult}
  smooth_boundary_subscheme : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((SchemeGeometry.boundary_ideal_sheaf T j hj).subschemeι ≫ T.structure_morphism_to_spec)
  boundary_condition_of_normalized_gap_basis : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      boundary_resolution_condition T.structure_morphism_to_spec (SchemeGeometry.boundary_ideal_sheaf T j hj) T.boundary
  boundary_support_subset_order_locus_1 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme)) ⊆
        order_at_least_locus T.ideal T.mult

end SchemeGeometry_7
