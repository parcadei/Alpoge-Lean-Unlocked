import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.MemOrderAtLeastLocus_M29553
import R.StableUnderBaseChangedEndomorphism_M91027
import R.IdentityBoundaryCondition_M00602
import R.ContDiffClmApplyOfContDiff_M10244
import R.BoundaryStepSpec_M33294
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.BoundarySubschemeNoetherian_M18104
import R.SmoothPushforward_M01475
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

structure FiniteResolutionCriterion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) : Prop where
  normalized_basis_local_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ →
            (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
                (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                      (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
                  T.structure_morphism_to_spec T.ideal T.mult T.boundary
  normalized_basis_ideal_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
            ∀ (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemeGeometry.boundary_ideal_sheaf T j hj)),
              (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
                  (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                  (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                        (SchemeGeometry.resolve_boundary_step hres hno T j hj
                          (SchemeGeometry.boundary_ideal T j hj)
                          (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
                    T.structure_morphism_to_spec T.ideal T.mult T.boundary
  normalized_gap_basis_criterion_1 :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ → (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing
  normalized_basis_chart_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ →
            (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
                (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj
                            (SchemeGeometry.distinguished_ideal T)
                            (SchemeGeometry.boundary_ideals T) s hpr).obj i)),
                    ideal_order_at ((SchemeGeometry.resolve_boundary_step hres hno T j hj
                          (SchemeGeometry.distinguished_ideal T)
                          (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  normalized_basis_boundary_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
            ∀ (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemeGeometry.boundary_ideal_sheaf T j hj)),
              (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
                  (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                              (SchemeGeometry.resolve_boundary_step hres hno T j hj
                                (SchemeGeometry.boundary_ideal T j hj)
                                (SchemeGeometry.boundary_at_index T j hj) s hpr)).obj i)),
                      ideal_order_at ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                            (SchemeGeometry.resolve_boundary_step hres hno T j hj
                              (SchemeGeometry.boundary_ideal T j hj)
                              (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  boundary_specialization_of_resolution :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ →
            (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
                (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                order_at_least_locus (s.ideal s.length) T.mult = ∅ →
                  order_at_least_locus ((SchemeGeometry.resolve_boundary_step hres hno T j hj
                          (SchemeGeometry.distinguished_ideal T)
                          (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (SchemeGeometry.boundary_resolution_step hres hno T j hj
                            (SchemeGeometry.distinguished_ideal T)
                            (SchemeGeometry.boundary_ideals T) s hpr s.length)).support = ∅
  boundary_identity_of_resolution :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
            ∀ (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemeGeometry.boundary_ideal_sheaf T j hj)),
              (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
                  (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                  order_at_least_locus (s.ideal s.length) T.mult = ∅ →
                    order_at_least_locus ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                            (SchemeGeometry.resolve_boundary_step hres hno T j hj
                              (SchemeGeometry.boundary_ideal T j hj)
                              (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (SchemeGeometry.boundary_resolution_step hres hno T j hj
                              (SchemeGeometry.boundary_ideal T j hj)
                              (SchemeGeometry.boundary_at_index T j hj) s hpr s.length)).support :
                          Set ↥((SchemeGeometry.resolve_boundary_step hres hno T j hj
                              (SchemeGeometry.boundary_ideal T j hj)
                              (SchemeGeometry.boundary_at_index T j hj) s hpr).obj s.length))) = ∅
  boundary_substitution_of_mult_one :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower) (hc' : d'.admissible_scheme_tower),
          compatible_blowup_sequences ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
            compatible_blowup_sequences φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
              (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  scheme_morphism_compatibility :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : SchemeTowerOver S) (d' : SchemeTowerOver S') (hc : d.admissible_scheme_tower) (hc' : d'.admissible_scheme_tower),
          scheme_data_compatible ψ d'.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
            scheme_data_compatible φ (lift_closed_immersion_tower σ' d' hres hno hc').blowup_sequence_of_tower_with_centers
              (lift_closed_immersion_tower σ d hres hno hc).blowup_sequence_of_tower_with_centers
  normalized_basis_order_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ →
            (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
                (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                ∀ i ≤ s.length,
                  ((SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                            (SchemeGeometry.boundary_ideals T) s hpr).ideal_transform_tower
                        T.ideal T.mult i).comap
                      (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                        (SchemeGeometry.boundary_ideals T) s hpr i) = s.ideal i
  normalized_basis_global_condition :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
            ∀ (hb : ideal_morphism_condition (CategoryTheory.CategoryStruct.id T.scheme)
                (SchemeGeometry.boundary_ideal_sheaf T j hj)),
              (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
                  (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).admissible_scheme_tower),
                  ∀ i ≤ s.length,
                    ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                              (SchemeGeometry.resolve_boundary_step hres hno T j hj
                                (SchemeGeometry.boundary_ideal T j hj)
                                (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_transform_tower
                          T.ideal T.mult (i + 1)).comap
                        (SchemeGeometry.boundary_resolution_step hres hno T j hj
                          (SchemeGeometry.boundary_ideal T j hj)
                          (SchemeGeometry.boundary_at_index T j hj) s hpr i) = s.ideal i
  of_normalized_gap_basis :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.stable_under_base_changed_endomorphism L f).theta_value_entry_nonvanishing →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.stable_under_base_changed_endomorphism L f).boundary.length),
            SchemeGeometry.boundary_ideal_sheaf (T.stable_under_base_changed_endomorphism L f) j hj' =
              (SchemeGeometry.boundary_ideal_sheaf T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
  normalized_gap_condition_2 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.structure_morphism_to_spec = q →
          (T.pullback_scheme_data Y q h).theta_value_entry_nonvanishing →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.pullback_scheme_data Y q h).boundary.length),
              SchemeGeometry.boundary_ideal_sheaf (T.pullback_scheme_data Y q h) j hj' =
                (SchemeGeometry.boundary_ideal_sheaf T j hj).comap h
  boundary_ideal_sheaf_eq_top_of_mult_eq_one :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.structure_morphism_to_spec) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).theta_value_entry_nonvanishing →
            T.ideal = ideal_sheaf_image_1 (T.boundary.get ⟨j, hj⟩).subschemeι J →
              SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤

theorem FiniteResolutionCriterion.boundary_resolution_of_finite_criterion {hres : scheme_resolution_property_3.{u}}
    {hno : noetherian_of_ideal_morphism_condition.{u}} (h : FiniteResolutionCriterion hres hno) :
    BoundaryResolutionConditions hres hno :=
  { exists_boundary_ideal := fun T hV _ j hj =>
      exists_boundary_power_factor T hV j hj
    normalized_basis_local_condition := h.normalized_basis_local_condition
    normalized_basis_ideal_condition := h.normalized_basis_ideal_condition
    identity_boundary_condition := fun T hV j hj => identity_boundary_condition T hV j hj
    normalized_gap_reduction := fun T hV h_mem_1786 h_loc_16078 j hj int_109 =>
      SchemeGeometry.boundary_normalized_of_ideal_top T hV h_mem_1786 h_loc_16078 j hj int_109
    normalized_gap_basis_criterion_1 := h.normalized_gap_basis_criterion_1
    normalized_basis_chart_condition := h.normalized_basis_chart_condition
    normalized_basis_boundary_condition := h.normalized_basis_boundary_condition
    boundary_specialization_of_resolution := h.boundary_specialization_of_resolution
    boundary_identity_of_resolution := h.boundary_identity_of_resolution
    boundary_substitution_of_mult_one := h.boundary_substitution_of_mult_one
    scheme_morphism_compatibility := h.scheme_morphism_compatibility
    normalized_basis_order_condition := h.normalized_basis_order_condition
    normalized_basis_global_condition := h.normalized_basis_global_condition
    of_normalized_gap_basis := h.of_normalized_gap_basis
    normalized_gap_condition_2 := h.normalized_gap_condition_2
    boundary_ideal_sheaf_eq_top_of_mult_eq_one := h.boundary_ideal_sheaf_eq_top_of_mult_eq_one
    smooth_boundary_subscheme := fun T hV j hj => boundary_subscheme_smooth T hV j hj
    boundary_condition_of_normalized_gap_basis := fun T hV j hj => boundary_condition_of_normalized_gap_basis T hV j hj
    boundary_support_subset_order_locus_1 := fun T hV j hj => boundary_support_subset_order_locus T hV j hj }

end SchemeGeometry_7

end
