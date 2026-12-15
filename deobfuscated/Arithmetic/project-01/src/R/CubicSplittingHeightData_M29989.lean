import Mathlib
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.MarkedIdealReductionOfTwoLe_M44920
import R.CubicSplittingHeightTransfer_M17238
import R.TerminalBoundaryBound_M96559
import R.CartesianSchemeTowerMap_M00782
import R.SmoothPushforward_M01475
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.SchemeTowerIdealConditions_M49967
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry_7

namespace SchemeConstructions_1

@[reducible] def specialization_by_dimension (A : ℕ → scheme_parameter_type.{u}) (T : SchemeOverField.{u}) :
    ∀ S : SchemeOverField.{u}, S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization :=
  fun S _ j => A j S

noncomputable def combine_ideal_sheaf_loci (hinv : IdealSheafLocusInvariance.{u}) (A : ℕ → scheme_parameter_type.{u}) :
    scheme_parameter_type.{u} :=
  fun T => SchemeGeometry_1.recursive_specialization hinv T (specialization_by_dimension A T)

@[simp] theorem specialization_by_dimension_eq (hinv : IdealSheafLocusInvariance.{u}) (A : ℕ → scheme_parameter_type.{u})
    (T : SchemeOverField.{u}) :
    combine_ideal_sheaf_loci hinv A T = SchemeGeometry_1.recursive_specialization hinv T (specialization_by_dimension A T) := rfl

structure CubicSplittingHeightData (P : ℕ → Prop) (T : SchemeOverField.{u}) : Prop where
  dimension_condition : P T.dim
  smooth_ideal_reduction : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)
  order_locus_nonempty : (order_at_least_locus T.ideal T.mult).Nonempty
  valid : T.theta_value_entry_nonvanishing

theorem CubicSplittingHeightData.order_locus_ne_empty {P : ℕ → Prop} {T : SchemeOverField.{u}} (h : CubicSplittingHeightData P T) :
    order_at_least_locus T.ideal T.mult ≠ ∅ :=
  h.order_locus_nonempty.ne_empty

def cubic_splitting_scheme_morphism_condition {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev transform_tower (hinv : IdealSheafLocusInvariance.{u}) (A : ℕ → scheme_parameter_type.{u})
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) :
    IdealSheafTowerWithProjections (SchemeAlgebra.scheme_transform T wed_100).structure_morphism_to_spec
      (SchemeAlgebra.scheme_transform T wed_100).ideal (SchemeAlgebra.scheme_transform T wed_100).mult
      (SchemeAlgebra.scheme_transform T wed_100).boundary :=
  SchemeAlgebra.transformed_ideal_tower T wed_100 hinv (specialization_by_dimension A T)

structure ProperCenterCondition (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) : Prop where
  finite_type_scheme_reduction : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
    ∀ i < (transform_tower hinv A T h.valid).length,
      (transform_tower hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T), T.mult = 1 →
    ∀ i < (transform_tower hinv A T h.valid).length,
      MarkedIdealReduction ((transform_tower hinv A T h.valid).boundary_tower_of_maximal.extend_by_product i)
        ((transform_tower hinv A T h.valid).boundary_tower_of_maximal.structure_morphism_to_spec i ≫
          (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec)
        ((transform_tower hinv A T h.valid).boundary_tower_of_maximal.ideal i) 1
        ((transform_tower hinv A T h.valid).boundary_tower_of_maximal.product_extension_locus i)
        ((transform_tower hinv A T h.valid).boundary_tower_of_maximal.center i)
  submodule_descent : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
    ∃ d : SchemeTowerOver T.scheme,
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (transform_tower hinv A T h.valid).toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers
  exists_quotient_derivation_of_etale : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structure_morphism_to_spec = q →
      ideal_sheaf_over_field_condition T.structure_morphism_to_spec (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).theta_value_entry_nonvanishing →
      T.ideal = ideal_sheaf_image_1 e J →
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (transform_tower hinv A T h.valid).toSchemeTowerOver.blowup_sequence_of_tower_with_centers
        (A 0 (T.with_boundary [Scheme.Hom.ker e])).toBlowupSequence_1
  smooth_scheme_of_char_zero : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
    order_at_least_locus ((transform_tower hinv A T h.valid).ideal (transform_tower hinv A T h.valid).length)
      (SchemeAlgebra.boundary_length_1 T) = ∅

structure SchemeInductionRules (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u}) : Prop where
  scheme_condition_13 : center_extension_condition.{u}
  field_scheme_comparison : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      cubic_splitting_scheme_morphism_condition g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      MarkedIdealReduction W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      MarkedIdealReduction W p N μ Mem Z
  base_change : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      (∀ x : ↥((T.stable_under_base_changed_endomorphism L f).with_boundary E').scheme,
        ideal_order_at ((T.stable_under_base_changed_endomorphism L f).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      compatible_blowup_sequences (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (combine_ideal_sheaf_loci hinv A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
        (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1
  char_zero_scheme_condition_3 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.stable_under_base_changed_endomorphism L f).scheme.IdealSheafData),
      SchemeOverField.boundary_list_relation (T.stable_under_base_changed_endomorphism L f).boundary E' →
      ((T.stable_under_base_changed_endomorphism L f).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.stable_under_base_changed_endomorphism L f).with_boundary E').dim →
      (∀ x : ↥((T.stable_under_base_changed_endomorphism L f).with_boundary E').scheme,
        ideal_order_at ((T.stable_under_base_changed_endomorphism L f).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      scheme_data_compatible (pullback.fst T.structure_morphism_to_spec (spec_map_of_field_hom T.base L f))
        (combine_ideal_sheaf_loci hinv A ((T.stable_under_base_changed_endomorphism L f).with_boundary E')).toBlowupSequence_1
        (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1
  cubic_height_tower_condition : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) (d : SchemeTowerOver T.scheme)
      (D : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (transform_tower hinv A T h.valid).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
      (i : ℕ) (hi : i ≤ (transform_tower hinv A T h.valid).length),
      cubic_splitting_scheme_morphism_condition
        (D.comp i ((transform_tower hinv A T h.valid).le_boundary_tower_length hi))
  cubic_splitting_tower_criterion : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) (d : SchemeTowerOver T.scheme),
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (transform_tower hinv A T h.valid).toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (transform_tower hinv A T h.valid).length,
        IsLocallyNoetherian ((transform_tower hinv A T h.valid).obj i))
  ideal_sheaf_tower_spec : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) (d : SchemeTowerOver T.scheme),
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (transform_tower hinv A T h.valid).toSchemeTowerOver.blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers →
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec (SchemeAlgebra.gap_basis_ideal T h.valid)
        (SchemeAlgebra.boundary_length_1 T) T.boundary
  normalized_gap_condition_3 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (d : SchemeTowerOver T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec I m (SchemeGeometry_1.cubic_splitting_height_transfer T).boundary →
      d.SchemeTowerIdealConditions T.structure_morphism_to_spec I m T.boundary
  order_le : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.UltrafilterSpecialization) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.toBlowupSequence_1.extend_by_product i), ideal_order_at (s.ideal i) x ≤ (T.mult : ℕ∞)
  char_zero_scheme_condition_2 : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q g).boundary E' →
      ((T.pullback_scheme_data Y q g).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q g).with_boundary E').dim →
      (∀ x : ↥((T.pullback_scheme_data Y q g).with_boundary E').scheme,
        ideal_order_at ((T.pullback_scheme_data Y q g).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      compatible_blowup_sequences g
        (combine_ideal_sheaf_loci hinv A ((T.pullback_scheme_data Y q g).with_boundary E')).toBlowupSequence_1
        (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1
  char_zero_scheme_condition : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → P T.dim →
      (∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.structure_morphism_to_spec = q →
    ∀ E' : List Y.IdealSheafData,
      SchemeOverField.boundary_list_relation (T.pullback_scheme_data Y q g).boundary E' →
      ((T.pullback_scheme_data Y q g).with_boundary E').theta_value_entry_nonvanishing →
      P ((T.pullback_scheme_data Y q g).with_boundary E').dim →
      (∀ x : ↥((T.pullback_scheme_data Y q g).with_boundary E').scheme,
        ideal_order_at ((T.pullback_scheme_data Y q g).with_boundary E').ideal x ≤ (T.mult : ℕ∞)) →
      scheme_data_compatible g
        (combine_ideal_sheaf_loci hinv A ((T.pullback_scheme_data Y q g).with_boundary E')).toBlowupSequence_1
        (combine_ideal_sheaf_loci hinv A T).toBlowupSequence_1
  structure_map_flat : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
      AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection T h.valid)
  surjective_of_finite_local_ideals : ∀ (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T),
      AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection T h.valid)
  normalized_gap_reduction_2 : ∀ (T : SchemeOverField.{u}), T.theta_value_entry_nonvanishing →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structure_morphism_to_spec = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).theta_value_entry_nonvanishing →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) (ideal_sheaf_image_1 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).theta_value_entry_nonvanishing ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) (ideal_sheaf_image_1 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  multiplicity_one_case : ∀ (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing), T.mult = 1 →
      SchemeAlgebra.gap_basis_ideal T wed_100 = T.ideal
  transform_normalized_gap_basis : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → (SchemeGeometry_1.cubic_splitting_height_transfer T).theta_value_entry_nonvanishing
  empty_boundary_case : ∀ T : SchemeOverField.{u}, T.theta_value_entry_nonvanishing → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.structure_morphism_to_spec = q →
      ideal_sheaf_over_field_condition T.structure_morphism_to_spec (Scheme.Hom.ker e) →
      (T.with_boundary [Scheme.Hom.ker e]).theta_value_entry_nonvanishing

end SchemeConstructions_1

end SchemeGeometry_7
