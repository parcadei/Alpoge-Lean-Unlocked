import Mathlib
import R.SchemeResolutionProperty_M25534
import R.IdealSheafImageEqKernel_M61719
import R.IdealSheafPullbackEqComap_M66304
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.MapComapClosedImmersion_M18840
import R.StableUnderBaseChangedEndomorphism_M91027
import R.SupportComapIso_M53566
import R.MarkedTransformMono_M09352
import R.MarkedIdealReductionOfTwoLe_M44920
import R.ContDiffClmApplyOfContDiff_M49707
import R.PowerSeriesLiftStep_M05604
import R.ContDiffClmApplyOfContDiff_M10244
import R.SchemeReductionPrinciples_M51575
import R.BoundaryIdealsEq_M76172
import R.NoetherianSchemeCondition_M87560
import R.CubicSplittingHeightTransfer_M17238
import R.SmoothPushforward_M01475
import R.TowerAmbientEmbedding_M28606
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.HomCongruenceOfTraceNondegenerate_M31313
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeGeometry

abbrev boundary_specialization_step (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    T.UltrafilterSpecialization :=
  ((resolve_boundary_step hres hno T j hj (distinguished_ideal T) (boundary_ideals T) s hpr).ideal_sheaf_tower_of_centers
      T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal

abbrev boundary_specialization (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (boundary_ideal_sheaf T j hj))
    (s : (boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
      T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    T.UltrafilterSpecialization :=
  ((SchemeTowerOver.extend_tower_map (boundary_ideal_sheaf T j hj) hb
        (resolve_boundary_step hres hno T j hj (boundary_ideal T j hj) (boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
      T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal

end SchemeGeometry

structure BoundaryOpennessCriterion (hres : scheme_resolution_property_3.{u})
    (hno : noetherian_of_ideal_morphism_condition.{u}) : Prop where
  boundary_component_condition_1 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme))
  boundary_specialization_of_step :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
          (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
            (SchemeGeometry.boundary_ideals T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (SchemeGeometry.boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).isoZero.hom
  boundary_resolution_kernel :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
      (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
          (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
            (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
            (SchemeGeometry.boundary_at_index T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (SchemeGeometry.boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero.hom).comap
          ((SchemeGeometry.boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).transition_map 0)
  boundary_specialization_condition :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.UltrafilterSpecialization),
      ideal_sheaf_over_field_condition (S.boundary_structure_morphism 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  resolve_boundary_specialization :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
          (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.product_extension_locus t ⊆
          ⇑(SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr t) ⁻¹'
            ((SchemeGeometry.boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_stage_locus j t)
  resolve_fixed_boundary_specialization :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
      (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
          (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
            (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.product_extension_locus t ⊆
          ⇑(SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr t) ⁻¹'
            ((SchemeGeometry.boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_stage_locus j (t + 1))
  one_le_mult : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → 1 ≤ T.mult
  gap_basis_compatibility :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤ →
        (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
          (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
          (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
                T.structure_morphism_to_spec T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          ideal_sheaf_over_field_condition ((SchemeGeometry.boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
                (SchemeGeometry.boundary_ideals T) s hpr t))
  gap_basis_bound :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤ →
        ∀ (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj)),
        (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
          (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
          (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
              (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
                T.structure_morphism_to_spec T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          ideal_sheaf_over_field_condition ((SchemeGeometry.boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr t))
  boundary_tower_specialization :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
          (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.boundary_structure_morphism t =
          SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.distinguished_ideal T)
              (SchemeGeometry.boundary_ideals T) s hpr t ≫
            (SchemeGeometry.boundary_specialization_step hres hno T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism t
  fixed_boundary_tower_specialization :
    ∀ (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
      (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
      (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
      (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
          (SchemeGeometry.resolve_boundary_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
            (SchemeGeometry.boundary_at_index T j hj) s hpr)).SchemeTowerIdealConditions
            T.structure_morphism_to_spec T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.boundary_structure_morphism t =
          SchemeGeometry.boundary_resolution_step hres hno T j hj (SchemeGeometry.boundary_ideal T j hj)
              (SchemeGeometry.boundary_at_index T j hj) s hpr t ≫
            (SchemeGeometry.boundary_specialization hres hno T j hj hb s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1)
  closed_immersion_condition :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((ideal_sheaf_image_1 f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  boundary_gap_condition_1 :
    ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((SchemeGeometry.boundary_ideal_sheaf T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def boundary_specialization_condition_1 (T : SchemeOverField.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.UltrafilterSpecialization) : Prop :=
  ∃ (D : (t : ℕ) → (S.extend_by_product t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, ideal_sheaf_over_field_condition (S.boundary_structure_morphism t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.extend_by_product t)) ⊆ ((D t).support : Set ↥(S.extend_by_product t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.extend_by_product 0)))) ∧
      D 1 = (D 0).comap (S.transition_map 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = transform_ideal_sheaf (S.transition_map t) (S.center t) (D t)) ∧
    (order_at_least_locus S.boundary_product_ideal T.mult ∩ ((D S.length).support : Set ↥(S.extend_by_product S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundary_stage_locus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        MarkedIdealTransform (D t).subscheme ((D t).subschemeι ≫ S.boundary_structure_morphism t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundary_stage_locus j t)
          ((S.center t).comap (D t).subschemeι))

private theorem boundary_divisor_sequence {T : SchemeOverField.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.UltrafilterSpecialization) (len : ℕ) (D : (t : ℕ) → (S.extend_by_product t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, ideal_sheaf_over_field_condition (S.boundary_structure_morphism t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.extend_by_product t)) ⊆ ((D t).support : Set ↥(S.extend_by_product t)))
    (h5 : ∀ t < len, D (t + 1) = transform_ideal_sheaf (S.transition_map t) (S.center t) (D t))
    (abv_100 : order_at_least_locus (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.extend_by_product len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundary_stage_locus j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        MarkedIdealTransform (D t).subscheme ((D t).subschemeι ≫ S.boundary_structure_morphism t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundary_stage_locus j t)
          ((S.center t).comap (D t).subschemeι)) :
    boundary_specialization_condition_1 T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun h_ne_zero_1195 => Bool.noConfusion h_ne_zero_1195, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [IdealBoundarySequence.terminal_ideal_eq]
  exact abv_100

private theorem boundary_tower_step {T : SchemeOverField.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.UltrafilterSpecialization) (len : ℕ) (hlen : S.length = len + 1)
    (padic_field_derivation : (S.extend_by_product 0).IdealSheafData) (DomainScaleBound : (t : ℕ) → (S.extend_by_product (t + 1)).IdealSheafData)
    (h_le_8729 : ideal_sheaf_over_field_condition (S.boundary_structure_morphism 0) padic_field_derivation)
    (h1b : ∀ t ≤ len, ideal_sheaf_over_field_condition (S.boundary_structure_morphism (t + 1)) (DomainScaleBound t))
    (h2 : padic_field_derivation = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.extend_by_product 0)) ⊆ (padic_field_derivation.support : Set ↥(S.extend_by_product 0)))
    (h_le_2024 : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.extend_by_product (t + 1))) ⊆
        ((DomainScaleBound t).support : Set ↥(S.extend_by_product (t + 1))))
    (h4 : IsOpen (⇑padic_field_derivation.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.extend_by_product 0))))
    (h_loc_2751 : DomainScaleBound 0 = padic_field_derivation.comap (S.transition_map 0))
    (h5 : ∀ t < len, DomainScaleBound (t + 1) =
        transform_ideal_sheaf (S.transition_map (t + 1)) (S.center (t + 1)) (DomainScaleBound t))
    (abv_100 : order_at_least_locus (S.ideal (len + 1)) T.mult ∩
             ((DomainScaleBound len).support : Set ↥(S.extend_by_product (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (DomainScaleBound t).subscheme.IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥(DomainScaleBound t).subscheme,
            (DomainScaleBound t).subschemeι x ∉ S.boundary_stage_locus j (t + 1) →
              ∃ V : (DomainScaleBound t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (DomainScaleBound t).subschemeι).comap V.ι) ∧
        MarkedIdealTransform (DomainScaleBound t).subscheme ((DomainScaleBound t).subschemeι ≫ S.boundary_structure_morphism (t + 1)) J T.mult
          (⇑(DomainScaleBound t).subschemeι ⁻¹' S.boundary_stage_locus j (t + 1))
          ((S.center (t + 1)).comap (DomainScaleBound t).subschemeι)) :
    boundary_specialization_condition_1 T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.extend_by_product t).IdealSheafData) padic_field_derivation
      (fun t' _ => DomainScaleBound t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact h_le_8729
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact h_le_2024 t (by omega)
  · intro _
    refine ⟨?_, h4, h_loc_2751⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [IdealBoundarySequence.terminal_ideal_eq, hlen]
    exact abv_100
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem comap_image_closed_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (ideal_sheaf_image_1 f I).comap f = I :=
  map_comap_closed_immersion f I

private theorem comap_iso_locus_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : order_at_least_locus I m = (∅ : Set ↥Y)) :
    order_at_least_locus (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [order_locus_comap_iso, h, Set.preimage_empty]

private theorem marked_locus_pullback {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (elimination_ideal : X ⟶ Spec (CommRingCat.of k)) (self_adjoint_lie_projection_reindex : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (h_arg_3379 : Set ↥Y)
    (h_loc_7338 ZY : Y.IdealSheafData)
    (hp : elimination_ideal = f ≫ self_adjoint_lie_projection_reindex)
    (h_mem_862 : Mem ⊆ ⇑f ⁻¹' h_arg_3379)
    (hIY : h_loc_7338.comap f = I)
    (h_le_5853 : ZY = ideal_sheaf_image_1 f Z)
    (hnz : is_admissible_center I)
    (h_loc_16015 : MarkedIdealTransform X elimination_ideal I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      is_admissible_center J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ h_arg_3379 →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (h_loc_7338.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      MarkedIdealTransform (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ self_adjoint_lie_projection_reindex) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_arg_3379)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ self_adjoint_lie_projection_reindex =
      (ker_subscheme_iso_source f).hom ≫ elimination_ideal := by
    rw [hp, ← Category.assoc, kernel_subscheme_iso_hom_comp]
  have local_valuation_transfer_of_variable_family : I.comap (ker_subscheme_iso_source f).hom =
      h_loc_7338.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← kernel_subscheme_iso_hom_comp f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (ker_subscheme_iso_source f).hom,
    admissible_center_comap_iso (ker_subscheme_iso_source f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) local_valuation_transfer_of_variable_family
  · have h_loc_12598 := MarkedIdealTransform.transform_compatible_with_iso (ker_subscheme_iso_source f) hpe h_loc_16015
    have hsub : ⇑(ker_subscheme_iso_source f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' h_arg_3379 := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := h_mem_862 hx
      rw [Set.mem_preimage] at h2
      have analytic_polynomial_condition_of_special_linear : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(ker_subscheme_iso_source f).hom x) := by
        rw [← kernel_subscheme_iso_hom_comp f]
        simp
      rw [Set.mem_preimage, analytic_polynomial_condition_of_special_linear]
      exact h2
    have h_loc_22377 : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (ker_subscheme_iso_source f).hom := by
      rw [h_le_5853, ← kernel_subscheme_iso_hom_comp f, Scheme.IdealSheafData.comap_comp,
        comap_image_closed_immersion f Z]
    rw [h_loc_22377]
    exact marked_transform_mono_1 hsub h_loc_12598

private theorem boundary_locus_empty_initial {T : SchemeOverField.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.UltrafilterSpecialization) (hlen : S.length = 0)
    (eval2_smul_of_is_homogeneous : ideal_sheaf_over_field_condition (S.boundary_structure_morphism 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    boundary_specialization_condition_1 T j hj S := by
  refine boundary_divisor_sequence j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.extend_by_product t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact eval2_smul_of_is_homogeneous
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : order_at_least_locus (S.ideal 0) T.mult = (∅ : Set ↥(S.extend_by_product 0)) := by
      rw [IdealBoundarySequence.eq_zero_of_pderiv_closed]
      exact comap_iso_locus_empty S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem boundary_replacement_sequence (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (SchemeGeometry.replace_boundary_data T j hj I₀ E₀).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj I₀ E₀ s hpr
          (t + 1)) =
      transform_ideal_sheaf
        ((SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj I₀ E₀ s hpr).map t)
        ((SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length := by
    rw [show (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.length = s.length from
      IdealSheafTowerWithProjections.compatible_tower_length s]
    exact ht
  exact closed_immersion_tower_comparison (T.boundary.get ⟨j, hj⟩).subschemeι
    (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver hres noetherian_scheme_condition hpr t hlt

private def resolution_tower_data (hres : scheme_resolution_property_3.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).extend_by_product
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr t)

private theorem resolution_tower_admissibility (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).length =
      s.length :=
  SchemeGeometry.replace_boundary_sequence_1 hres noetherian_scheme_condition T j hj
    (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr

private theorem boundary_order_stage_condition (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤)
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      ideal_sheaf_over_field_condition
        ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism t)
        (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t) :=
  h_loc_8965.gap_basis_compatibility T hV hO hD j hj htop h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1

private theorem boundary_specialization_order_1 (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
          uniform_intermediate_valuation_condition_1).isoZero.hom :=
  h_loc_8965.boundary_specialization_of_step T j hj s hpr uniform_intermediate_valuation_condition_1

private theorem admissible_tower_of_compatible_centers (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).center t =
      ideal_sheaf_image_1 (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr t)
        (s.center t) :=
  SchemeGeometry.boundary_resolution_of_noetherian hres noetherian_scheme_condition
    T j hj (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr t

private theorem boundary_specialization_locus (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
          uniform_intermediate_valuation_condition_1).center t).support :
        Set ↥((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product t)) ⊆
      ((resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).support :
        Set ↥((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product t)) := by
  have := SchemeGeometry.boundary_replacement_resolution hres
    noetherian_scheme_condition T j hj (SchemeGeometry.distinguished_ideal T)
    (SchemeGeometry.boundary_ideals T) s hpr t
  rw [admissible_tower_of_compatible_centers hres T j hj s hpr uniform_intermediate_valuation_condition_1 t]
  exact h_loc_8965.closed_immersion_condition _ _
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr t) (s.center t)

private theorem resolution_tower_boundary (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 (t + 1) =
        transform_ideal_sheaf
          (((SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s
                hpr).ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary
              uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.transition_map t)
          (((SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s
                hpr).ideal_sheaf_tower_of_centers T.structure_morphism_to_spec T.ideal T.mult T.boundary
              uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.center t)
          (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t) := by
  intro t ht
  rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq]
  exact boundary_replacement_sequence hres T j hj (SchemeGeometry.distinguished_ideal T)
    (SchemeGeometry.boundary_ideals T) s hpr t ht

private theorem reduction_admissible_stage
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤)
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hfin : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    order_at_least_locus
        ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).ideal
          s.length) T.mult ∩
      ((resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 s.length).support :
        Set ↥((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product s.length)) = ∅ :=
  h_gt_5.boundary_specialization_of_resolution T hV hO hD j hj htop h_ne_zero_17 s hpr hfin

private theorem reduction_ideal_condition (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤)
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (h_loc_16015 : ∀ t < s.length,
      MarkedIdealTransform (s.extend_by_product t) (s.boundary_structure_morphism t) (s.ideal t) T.mult (s.product_extension_locus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subscheme.IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥(resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subscheme,
            (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subschemeι x ∉
                (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
                  uniform_intermediate_valuation_condition_1).boundary_stage_locus j t →
              ∃ V : (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
                      uniform_intermediate_valuation_condition_1).ideal t).comap
                    (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subschemeι).comap V.ι) ∧
        MarkedIdealTransform (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subscheme
          ((resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subschemeι ≫
            (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
              uniform_intermediate_valuation_condition_1).boundary_structure_morphism t) J T.mult
          (⇑(resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subschemeι ⁻¹'
            (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
              uniform_intermediate_valuation_condition_1).boundary_stage_locus j t)
          (((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
            uniform_intermediate_valuation_condition_1).center t).comap (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1 t).subschemeι) := by
  intro t ht
  have := SchemeGeometry.boundary_replacement_resolution hres
    noetherian_scheme_condition T j hj (SchemeGeometry.distinguished_ideal T)
    (SchemeGeometry.boundary_ideals T) s hpr t
  exact marked_locus_pullback
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr t)
    (s.boundary_structure_morphism t)
    ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).boundary_structure_morphism t)
    (s.ideal t) (s.center t) T.mult (s.product_extension_locus t)
    ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr
      uniform_intermediate_valuation_condition_1).boundary_stage_locus j t)
    ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).ideal t)
    ((SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1).center t)
    (h_loc_8965.boundary_tower_specialization T j hj s hpr uniform_intermediate_valuation_condition_1 t)
    (h_loc_8965.resolve_boundary_specialization T j hj s hpr uniform_intermediate_valuation_condition_1 t ht)
    (h_gt_5.normalized_basis_order_condition T hV hO hD j hj htop h_ne_zero_17 s hpr t (le_of_lt ht))
    (admissible_tower_of_compatible_centers hres T j hj s hpr uniform_intermediate_valuation_condition_1 t)
    (IdealBoundarySequence.admissible_center_tower_invariant scheme_ideal_principle h_ne_zero_17 s t (le_of_lt ht))
    (h_loc_16015 t ht)

private theorem reduction_boundary_condition (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : SchemeGeometry.boundary_ideal_sheaf T j hj = ⊤)
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage_1 T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T) s hpr).SchemeTowerIdealConditions
          T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (h_loc_16015 : ∀ t < s.length,
      MarkedIdealTransform (s.extend_by_product t) (s.boundary_structure_morphism t) (s.ideal t) T.mult (s.product_extension_locus t) (s.center t))
    (hfin : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    boundary_specialization_condition_1 T j hj
      (SchemeGeometry.boundary_specialization_step hres noetherian_scheme_condition T j hj s hpr uniform_intermediate_valuation_condition_1) :=
  boundary_divisor_sequence j hj _ s.length (resolution_tower_data hres T j hj s hpr uniform_intermediate_valuation_condition_1)
    (resolution_tower_admissibility hres T j hj s hpr uniform_intermediate_valuation_condition_1)
    (boundary_order_stage_condition hres h_loc_8965 T hV hO hD j hj htop h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1)
    (boundary_specialization_order_1 hres h_loc_8965 T j hj s hpr uniform_intermediate_valuation_condition_1)
    (fun t _ => boundary_specialization_locus hres h_loc_8965 T j hj s hpr uniform_intermediate_valuation_condition_1 t)
    (resolution_tower_boundary hres T j hj s hpr uniform_intermediate_valuation_condition_1)
    (reduction_admissible_stage hres h_gt_5 T hV hO hD j hj htop h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1 hfin)
    (reduction_ideal_condition hres h_gt_5 h_loc_8965 T hV hO hD j hj htop h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1 h_loc_16015)

private def boundary_resolution_data (hres : scheme_resolution_property_3.{u}) (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1).extend_by_product
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr t)

private theorem boundary_stage_resolution_3 (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (SchemeGeometry.replace_boundary_sequence_1 hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr)

private theorem boundary_stage_transform (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero =
      Iso.refl T.scheme :=
  SchemeTowerOver.extend_iso_zero_1 (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
    (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr)

private theorem boundary_stage_specialization_map (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1).center 0 =
      SchemeGeometry.boundary_ideal_sheaf T j hj :=
  SchemeTowerOver.extend_center_zero (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
    (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr)

private theorem boundary_stage_specialization_locus (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (boundary_stage_transform hres T j hj hb s hpr uniform_intermediate_valuation_condition_1)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem boundary_identity_order (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    (((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).center 0).support :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
            uniform_intermediate_valuation_condition_1).isoZero.hom).support) :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product 0)) := by
  rw [boundary_stage_specialization_map hres T j hj hb s hpr uniform_intermediate_valuation_condition_1,
    boundary_stage_specialization_locus hres T j hj hb s hpr uniform_intermediate_valuation_condition_1]
  exact h_loc_8965.boundary_gap_condition_1 T hV j hj

private theorem normalized_boundary_stage
    (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).isoZero.hom).subschemeι ⁻¹'
      ((((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).center 0).support) :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product 0))) := by
  rw [boundary_stage_specialization_map hres T j hj hb s hpr uniform_intermediate_valuation_condition_1,
    boundary_stage_specialization_locus hres T j hj hb s hpr uniform_intermediate_valuation_condition_1]
  exact h_loc_8965.boundary_component_condition_1 T hV j hj

private theorem boundary_stage_specialization_transform (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
        uniform_intermediate_valuation_condition_1).center (t + 1) =
      ideal_sheaf_image_1 (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
        (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr t)
        (s.center t) :=
  SchemeGeometry.boundary_resolution_of_noetherian hres noetherian_scheme_condition
    T j hj (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr t

private theorem boundary_identity_locus (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) (t : ℕ) :
    (((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).center (t + 1)).support :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product (t + 1))) ⊆
      ((boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).support :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product (t + 1))) := by
  have := SchemeGeometry.boundary_replacement_resolution hres
    noetherian_scheme_condition T j hj (SchemeGeometry.boundary_ideal T j hj)
    (SchemeGeometry.boundary_at_index T j hj) s hpr t
  rw [boundary_stage_specialization_transform hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t]
  exact h_loc_8965.closed_immersion_condition _ _
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr t)
    (s.center t)

private theorem boundary_stage_support (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
            (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr
            (t + 1)) =
        transform_ideal_sheaf
          ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
              (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr)).map (t + 1))
          ((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
              (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                (SchemeGeometry.boundary_ideal T j hj)
                (SchemeGeometry.boundary_at_index T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
              (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr
              t)) := by
  intro t ht
  rw [SchemeTowerOver.extend_tower_map_succ, SchemeTowerOver.extend_center_succ]
  exact boundary_replacement_sequence hres T j hj (SchemeGeometry.boundary_ideal T j hj)
    (SchemeGeometry.boundary_at_index T j hj) s hpr t ht

private theorem boundary_stage_ideal (hres : scheme_resolution_property_3.{u})
    (T : SchemeOverField.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 (t + 1) =
        transform_ideal_sheaf
          (((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                  (SchemeGeometry.boundary_ideal T j hj)
                  (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
              T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.transition_map (t + 1))
          (((SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
                (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
                  (SchemeGeometry.boundary_ideal T j hj)
                  (SchemeGeometry.boundary_at_index T j hj) s hpr)).ideal_sheaf_tower_of_centers
              T.structure_morphism_to_spec T.ideal T.mult T.boundary uniform_intermediate_valuation_condition_1).boundary_tower_of_maximal.center (t + 1))
          (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t) := by
  intro t ht
  rw [IdealSheafTowerWithProjections.boundary_tower_transition_eq, IdealSheafTowerWithProjections.boundary_tower_center_eq]
  exact boundary_stage_support hres T j hj hb s hpr t ht

private theorem boundary_order_restriction (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (eva_108 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      ideal_sheaf_over_field_condition
        ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1))
        (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t) :=
  h_loc_8965.gap_basis_bound T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1

private theorem boundary_identity_transform (hres : scheme_resolution_property_3.{u})
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary) :
    boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
            uniform_intermediate_valuation_condition_1).isoZero.hom).comap
        ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).transition_map 0) :=
  h_loc_8965.boundary_resolution_kernel T j hj hb s hpr uniform_intermediate_valuation_condition_1

private theorem reduction_order_control
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (eva_108 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (hfin : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    order_at_least_locus
        ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).ideal (s.length + 1)) T.mult ∩
      ((boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 s.length).support :
        Set ↥((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
          uniform_intermediate_valuation_condition_1).extend_by_product (s.length + 1))) = ∅ :=
  h_gt_5.boundary_identity_of_resolution T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr hfin

private theorem reduction_locus_control (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (eva_108 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (h_loc_16015 : ∀ t < s.length,
      MarkedIdealTransform (s.extend_by_product t) (s.boundary_structure_morphism t) (s.ideal t) T.mult (s.product_extension_locus t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subscheme.IdealSheafData,
        is_admissible_center J ∧
        (∀ x : ↥(boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subscheme,
            (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subschemeι x ∉
                (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
                  uniform_intermediate_valuation_condition_1).boundary_stage_locus j (t + 1) →
              ∃ V : (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
                      uniform_intermediate_valuation_condition_1).ideal (t + 1)).comap
                    (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subschemeι).comap V.ι) ∧
        MarkedIdealTransform (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subscheme
          ((boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subschemeι ≫
            (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
              uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1)) J T.mult
          (⇑(boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subschemeι ⁻¹'
            (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
              uniform_intermediate_valuation_condition_1).boundary_stage_locus j (t + 1))
          (((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
            uniform_intermediate_valuation_condition_1).center (t + 1)).comap
              (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t).subschemeι) := by
  intro t ht
  have := SchemeGeometry.boundary_replacement_resolution hres
    noetherian_scheme_condition T j hj (SchemeGeometry.boundary_ideal T j hj)
    (SchemeGeometry.boundary_at_index T j hj) s hpr t
  exact marked_locus_pullback
    (SchemeGeometry.boundary_resolution_step hres noetherian_scheme_condition T j hj
      (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s hpr t)
    (s.boundary_structure_morphism t)
    ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
      uniform_intermediate_valuation_condition_1).boundary_structure_morphism (t + 1))
    (s.ideal t) (s.center t) T.mult (s.product_extension_locus t)
    ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
      uniform_intermediate_valuation_condition_1).boundary_stage_locus j (t + 1))
    ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
      uniform_intermediate_valuation_condition_1).ideal (t + 1))
    ((SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr
      uniform_intermediate_valuation_condition_1).center (t + 1))
    (h_loc_8965.fixed_boundary_tower_specialization T j hj hb s hpr uniform_intermediate_valuation_condition_1 t)
    (h_loc_8965.resolve_fixed_boundary_specialization T j hj hb s hpr uniform_intermediate_valuation_condition_1 t ht)
    (h_gt_5.normalized_basis_global_condition T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr t (le_of_lt ht))
    (boundary_stage_specialization_transform hres T j hj hb s hpr uniform_intermediate_valuation_condition_1 t)
    (IdealBoundarySequence.admissible_center_tower_invariant scheme_ideal_principle h_ne_zero_17 s t (le_of_lt ht))
    (h_loc_16015 t ht)

private theorem reduction_specialization (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (T : SchemeOverField.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.theta_value_entry_nonvanishing)
    (hO : T.admissible_scheme_with_ideal) (hD : T.finite_type_ideal_condition hV.membership_eq)
    (j : ℕ) (hj : j < T.boundary.length)
    (eva_108 : SchemeGeometry.boundary_ideal_sheaf T j hj ≠ ⊤)
    (hb : ideal_morphism_condition (𝟙 T.scheme) (SchemeGeometry.boundary_ideal_sheaf T j hj))
    (h_ne_zero_17 : (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing)
    (s : (SchemeGeometry.boundary_stage T j hj).UltrafilterSpecialization)
    (hpr : (IdealSheafTowerWithProjections.compatible_tower_of_centers s).toSchemeTowerOver.admissible_scheme_tower)
    (uniform_intermediate_valuation_condition_1 : (SchemeTowerOver.extend_tower_map (SchemeGeometry.boundary_ideal_sheaf T j hj) hb
        (SchemeGeometry.resolve_boundary_step hres noetherian_scheme_condition T j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj) s
          hpr)).SchemeTowerIdealConditions T.structure_morphism_to_spec T.ideal T.mult T.boundary)
    (h_loc_16015 : ∀ t < s.length,
      MarkedIdealTransform (s.extend_by_product t) (s.boundary_structure_morphism t) (s.ideal t) T.mult (s.product_extension_locus t) (s.center t))
    (hfin : order_at_least_locus (s.ideal s.length) T.mult = ∅) :
    boundary_specialization_condition_1 T j hj
      (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1) :=
  boundary_tower_step j hj _ s.length (boundary_stage_resolution_3 hres T j hj hb s hpr uniform_intermediate_valuation_condition_1)
    ((T.boundary.get ⟨j, hj⟩).comap
      (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1).isoZero.hom)
    (boundary_resolution_data hres T j hj hb s hpr uniform_intermediate_valuation_condition_1)
    (h_loc_8965.boundary_specialization_condition T hV j hj
      (SchemeGeometry.boundary_specialization hres noetherian_scheme_condition T j hj hb s hpr uniform_intermediate_valuation_condition_1))
    (boundary_order_restriction hres h_loc_8965 T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1)
    rfl
    (boundary_identity_order hres h_loc_8965 T hV j hj hb s hpr uniform_intermediate_valuation_condition_1)
    (fun t _ => boundary_identity_locus hres h_loc_8965 T j hj hb s hpr uniform_intermediate_valuation_condition_1 t)
    (normalized_boundary_stage hres h_loc_8965 T hV j hj hb s hpr uniform_intermediate_valuation_condition_1)
    (boundary_identity_transform hres h_loc_8965 T j hj hb s hpr uniform_intermediate_valuation_condition_1)
    (boundary_stage_ideal hres T j hj hb s hpr uniform_intermediate_valuation_condition_1)
    (reduction_order_control hres h_gt_5 T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1 hfin)
    (reduction_locus_control hres h_gt_5 h_loc_8965 T hV hO hD j hj eva_108 hb h_ne_zero_17 s hpr uniform_intermediate_valuation_condition_1 h_loc_16015)

theorem marked_reduction_of_principles
    (hres : scheme_resolution_property_3.{u})
    (h_gt_5 : SchemeReductionPrinciples hres noetherian_scheme_condition)
    (h_loc_8965 : BoundaryOpennessCriterion hres noetherian_scheme_condition)
    (n : ℕ) (L O : scheme_parameter_type.{u})
    (hL : MarkedReductionCertificate (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : SchemeOverField.{u}) (hV : T.theta_value_entry_nonvanishing), T.dim ≤ n → T.admissible_scheme_with_ideal →
      T.finite_type_ideal_condition hV.membership_eq → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length,
              ideal_sheaf_over_field_condition (((scheme_data_of_resolution hres).iterate_scheme_data L j T).boundary_structure_morphism t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((scheme_data_of_resolution hres).iterate_scheme_data L j T).isoZero.hom ∧
          (∀ t < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length,
              ((((scheme_data_of_resolution hres).iterate_scheme_data L j T).center t).support :
                  Set ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product t)) ⊆
                ((D t).support : Set ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product t))) ∧
          (b = true →
            0 < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((scheme_data_of_resolution hres).iterate_scheme_data L j T).center 0).support :
                Set ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product 0)))) ∧
            D 1 = (D 0).comap (((scheme_data_of_resolution hres).iterate_scheme_data L j T).transition_map 0)) ∧
          (∀ t < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                transform_ideal_sheaf (((scheme_data_of_resolution hres).iterate_scheme_data L j T).transition_map t)
                  (((scheme_data_of_resolution hres).iterate_scheme_data L j T).center t) (D t)) ∧
          (order_at_least_locus ((scheme_data_of_resolution hres).iterate_scheme_data L j T).boundary_product_ideal T.mult ∩
              ((D ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length).support :
                Set ↥(((scheme_data_of_resolution hres).iterate_scheme_data L j T).extend_by_product
                  ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length)) = ∅) ∧
          (∀ t < ((scheme_data_of_resolution hres).iterate_scheme_data L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              is_admissible_center J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((scheme_data_of_resolution hres).iterate_scheme_data L j T).boundary_stage_locus j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((scheme_data_of_resolution hres).iterate_scheme_data L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              MarkedIdealTransform (D t).subscheme
                ((D t).subschemeι ≫ ((scheme_data_of_resolution hres).iterate_scheme_data L j T).boundary_structure_morphism t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((scheme_data_of_resolution hres).iterate_scheme_data L j T).boundary_stage_locus j t)
                ((((scheme_data_of_resolution hres).iterate_scheme_data L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have h_loc_20041 : AlgebraicGeometry.IsNoetherian T.scheme :=
    SchemeGeometry.scheme_noetherian T hV
  show boundary_specialization_condition_1 T j hj ((scheme_data_of_resolution hres).iterate_scheme_data L j T)
  rw [power_series_lift_step hres L j T]
  by_cases hcs : order_at_least_locus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [SchemeGeometry.resolution_of_empty_order_locus hres noetherian_scheme_condition T
      (fun S _ => L S) j hj hcs]
    exact boundary_locus_empty_initial j hj
      (ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary)
      (initial_tower_length T.structure_morphism_to_spec T.ideal T.mult T.boundary)
      (h_loc_8965.boundary_specialization_condition T hV j hj
        (ideal_boundary_sequence_extension T.structure_morphism_to_spec T.ideal T.mult T.boundary)) hcs
  · have h_loc_9275 : (order_at_least_locus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases SchemeGeometry.boundary_component_of_normalized_gap_basis hres h_gt_5 L j T hV hj hO hD hcs with
      ⟨htop, hpr, h_loc_18299, heq⟩ | ⟨eva_108, hb, hpr, h_loc_18299, heq⟩
    · have h_ne_zero_17 : (SchemeGeometry.boundary_stage_1 T j hj).theta_value_entry_nonvanishing :=
        h_gt_5.normalized_gap_reduction T hV hO hD j hj htop
      have h_lt_100 : (SchemeGeometry.boundary_stage_1 T j hj).dim < n :=
        lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV h_loc_9275 j hj
          (SchemeGeometry.distinguished_ideal T) (SchemeGeometry.boundary_ideals T)) hdim
      have hfin : order_at_least_locus ((L (SchemeGeometry.boundary_stage_1 T j hj)).ideal
          (L (SchemeGeometry.boundary_stage_1 T j hj)).length) T.mult = ∅ := by
        have hr := hL.smooth_scheme_of_char_zero (SchemeGeometry.boundary_stage_1 T j hj) h_ne_zero_17 h_lt_100
        rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq] at hr
        exact hr
      rw [heq h_loc_18299]
      exact reduction_boundary_condition hres h_gt_5 h_loc_8965 T hV hO hD j hj htop h_ne_zero_17
        (L (SchemeGeometry.boundary_stage_1 T j hj)) hpr h_loc_18299
        (fun t ht => hL.cert (SchemeGeometry.boundary_stage_1 T j hj) h_ne_zero_17 h_lt_100 t ht) hfin
    · have h_ne_zero_17 : (SchemeGeometry.boundary_stage T j hj).theta_value_entry_nonvanishing :=
        h_gt_5.normalized_gap_basis_criterion_1 T hV hO hD j hj eva_108
      have h_lt_100 : (SchemeGeometry.boundary_stage T j hj).dim < n :=
        lt_of_lt_of_le (h_gt_5.boundary_step_spec T hV h_loc_9275 j hj
          (SchemeGeometry.boundary_ideal T j hj) (SchemeGeometry.boundary_at_index T j hj)) hdim
      have hfin : order_at_least_locus ((L (SchemeGeometry.boundary_stage T j hj)).ideal
          (L (SchemeGeometry.boundary_stage T j hj)).length) T.mult = ∅ := by
        have hr := hL.smooth_scheme_of_char_zero (SchemeGeometry.boundary_stage T j hj) h_ne_zero_17 h_lt_100
        rw [IdealBoundarySequence.terminal_iff_order_locus_empty, IdealBoundarySequence.terminal_ideal_eq] at hr
        exact hr
      rw [heq h_loc_18299]
      exact reduction_specialization hres h_gt_5 h_loc_8965 T hV hO hD j hj eva_108 hb h_ne_zero_17
        (L (SchemeGeometry.boundary_stage T j hj)) hpr h_loc_18299
        (fun t ht => hL.cert (SchemeGeometry.boundary_stage T j hj) h_ne_zero_17 h_lt_100 t ht) hfin

end SchemeGeometry_7

end
