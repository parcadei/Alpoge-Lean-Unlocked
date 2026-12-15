import Mathlib
import R.LiftUnique_M92452
import R.SchemeResolutionProperty_M25534
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.IdealSheavesNilOfSmooth_M93428
import R.MemOrderAtLeastLocus_M29553
import R.PlaneInterpolationBound_M40628
import R.MapComapClosedImmersion_M18840
import R.NonemptyOrderLocus_M10459
import R.IdealSheafMulMono_M23363
import R.StableUnderBaseChangedEndomorphism_M91027
import R.CoeIrreducibleClosedImage_M89387
import R.EventuallySiegelFamilyEstimate_M11996
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.ResolutionStepOfSmooth_M49351
import R.CubicSplittingHeightTransfer_M17238
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.CartesianSchemeTowerMap_M00782
import R.SchemeTowerOver_M88987
import R.SchemeIdealPrinciple_M07460
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

namespace SchemeConstructions_1

variable (hinv : IdealSheafLocusInvariance) (A : ℕ → scheme_parameter_type.{u})
variable {P : ℕ → Prop}

theorem gap_basis_ideal_of_mult_one (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (hm : T.mult = 1) :
    SchemeAlgebra.gap_basis_ideal T wed_100 = T.ideal := by
  have := wed_100.charZero
  have := wed_100.membership_eq
  have := wed_100.smooth
  simp only [SchemeAlgebra.gap_basis_ideal, hm, SchemeGeometry_7.relative_filtration_eq_coefficient_ideal, SchemeGeometry_7.multiplicity_bound_one,
    SchemeGeometry_7.iterated_coefficient_ideal_one]

theorem flat_normalized_projection (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) :
    AlgebraicGeometry.Flat (SchemeAlgebra.normalized_scheme_projection T h.valid) :=
  SchemeAlgebra.flat_normalized_projection_1 T h.valid

private theorem order_bound_of_nonempty_locus (htune : SchemeResolutionPrinciples.{u})
    (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing)
    (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (eva_108 : (order_at_least_locus T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      ideal_order_at (SchemeAlgebra.gap_basis_ideal T wed_100) x ≤ ((SchemeAlgebra.boundary_length_1 T : ℕ) : ℕ∞) := by
  have := wed_100.charZero
  have := wed_100.smooth
  have := wed_100.membership_eq
  have hmax : NonemptyOrderLocus T.ideal T.mult :=
    ⟨(order_bound_iff_1 T.ideal T.mult).mpr h_loc_11950, eva_108⟩
  have hlo_102 := htune.scheme_resolution_condition_holds.smooth_ideal_reduction T.base T.scheme T.structure_morphism_to_spec
    T.ideal T.mult wed_100.one_le_mult hmax (multiplicity_bound T.mult) (one_le_multiplicity_bound T.mult)
  have he0 : SchemeAlgebra.gap_basis_ideal T wed_100 = relative_ideal_filtration T.base T.structure_morphism_to_spec T.ideal T.mult := rfl
  have he : SchemeAlgebra.gap_basis_ideal T wed_100
      = iterated_coefficient_ideal T.base T.structure_morphism_to_spec T.ideal T.mult (multiplicity_bound T.mult) := by
    rw [he0, relative_filtration_eq_coefficient_ideal]
  have hm : SchemeAlgebra.boundary_length_1 T = multiplicity_bound T.mult := rfl
  intro x
  rw [he, hm]
  exact (order_bound_iff_1 _ _).mp hlo_102 x

theorem normalized_projection_surjective (htune : SchemeResolutionPrinciples.{u}) (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T) :
    AlgebraicGeometry.Surjective (SchemeAlgebra.normalized_scheme_projection T h.valid) :=
  SchemeAlgebra.surjective_of_finite_local_ideals T h.valid
    (SchemeGeometry_4.gap_basis_ideal_cover T h.valid
      (order_bound_of_nonempty_locus htune T h.valid h.smooth_ideal_reduction h.order_locus_nonempty))

theorem cubic_splitting_scheme_morphism_condition.blowup_compatible_of_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : cubic_splitting_scheme_morphism_condition f) :
    cubic_splitting_scheme_morphism_condition (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem cubic_splitting_scheme_morphism_condition.morphism_condition_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : cubic_splitting_scheme_morphism_condition g) :
    cubic_splitting_scheme_morphism_condition (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem morphism_condition_of_base_change {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : cubic_splitting_scheme_morphism_condition f') : cubic_splitting_scheme_morphism_condition f := by
  subst h
  exact hf

theorem morphism_condition_stage {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : cubic_splitting_scheme_morphism_condition g) {t : BlowupSequence_1 X'} {s : BlowupSequence_1 X}
    (D : CartesianSchemeTowerMap g t s) (i : ℕ) (hi : i ≤ t.length) :
    cubic_splitting_scheme_morphism_condition (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact morphism_condition_of_base_change D.cartesian_tower_comp_zero
      (cubic_splitting_scheme_morphism_condition.morphism_condition_comp t.isoZero.hom (g ≫ s.isoZero.inv)
        (cubic_splitting_scheme_morphism_condition.blowup_compatible_of_iso g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact SchemeGeometry_4.morphism_condition_fst (D.pullback n hn) (ih hn.le)

theorem transform_tower_index_bound (T : SchemeOverField.{u}) (h : CubicSplittingHeightData P T)
    (d : SchemeTowerOver T.scheme)
    (D : CartesianSchemeTowerMap (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (transform_tower hinv A T h.valid).boundary_tower_of_maximal.toBlowupSequence_1 d.blowup_sequence_of_tower_with_centers)
    (i : ℕ) (hi : i ≤ (transform_tower hinv A T h.valid).length) :
    cubic_splitting_scheme_morphism_condition
      (D.comp i ((transform_tower hinv A T h.valid).le_boundary_tower_length hi)) :=
  morphism_condition_stage
    (SchemeGeometry_4.normalized_projection_condition T h.valid) D i
    ((transform_tower hinv A T h.valid).le_boundary_tower_length hi)

theorem noetherian_tower_stage_1 (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : SchemeTowerOver X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.blowup_sequence_of_tower_with_centers.length := by
    rw [SchemeTowerOver.scheme_tower_of_centers_length]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.blowup_sequence_of_tower_with_centers.extend_by_product i) :=
    noetherian_extend_by_product d.blowup_sequence_of_tower_with_centers i hi'
  rwa [SchemeTowerOver.tower_of_centers_obj_1] at h

theorem transform_tower_stage_property (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (T : SchemeOverField.{u})
    (h : CubicSplittingHeightData P T) (d : SchemeTowerOver T.scheme)
    (_hd : scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (transform_tower hinv A T h.valid).blowup_sequence_of_tower_with_centers d.blowup_sequence_of_tower_with_centers) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (transform_tower hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((transform_tower hinv A T h.valid).obj i) := by
  have := h.valid.membership_eq
  have := h.valid.quasi_compact
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    noetherian_of_quasi_compact_locally_finite_type T.structure_morphism_to_spec
  have hlo_168 := SchemeAlgebra.gap_basis_ideal_compatibility T h.valid
    (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction)
  have hvc : (SchemeAlgebra.scheme_transform T h.valid).theta_value_entry_nonvanishing :=
    h_loc_6437.gap_basis_compatibility_2 T h.valid h.smooth_ideal_reduction hlo_168
  have := hvc.membership_eq
  have := hvc.quasi_compact
  have : IsNoetherianRing ↑(CommRingCat.of (SchemeAlgebra.scheme_transform T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (SchemeAlgebra.scheme_transform T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (SchemeAlgebra.scheme_transform T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (SchemeAlgebra.scheme_transform T h.valid).scheme :=
    noetherian_of_quasi_compact_locally_finite_type (SchemeAlgebra.scheme_transform T h.valid).structure_morphism_to_spec
  constructor
  · intro i hi
    have := noetherian_tower_stage_1 T.scheme d i hi
    infer_instance
  · intro i hi
    have := noetherian_tower_stage_1 (SchemeAlgebra.scheme_transform T h.valid).scheme
      (transform_tower hinv A T h.valid).toSchemeTowerOver i hi
    infer_instance

theorem stage_ideal_order_bound (h_loc_6437 : _root_.SchemeGeometry_7.ProperCenterCondition.{u}) (T : SchemeOverField.{u})
    (wed_100 : T.theta_value_entry_nonvanishing) (h_loc_11950 : ∀ x : ↥T.scheme, ideal_order_at T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.UltrafilterSpecialization) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.extend_by_product i)) :
    ideal_order_at (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  h_loc_6437.ideal_order_le_mult_of_specialization T wed_100 h_loc_11950 s i hi x

private theorem ideal_image_iso_inv {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    ideal_sheaf_image_1 φ.inv J = J.comap φ.hom := by
  have h1 : (ideal_sheaf_image_1 φ.inv J).comap φ.inv = J :=
    map_comap_closed_immersion φ.inv J
  have h2 : ((ideal_sheaf_image_1 φ.inv J).comap φ.inv).comap φ.hom = ideal_sheaf_image_1 φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc ideal_sheaf_image_1 φ.inv J = ((ideal_sheaf_image_1 φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem ideal_subscheme_pullback_condition (T : SchemeOverField.{u}) (wed_100 : T.theta_value_entry_nonvanishing) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.structure_morphism_to_spec = q)
    (J : Y.IdealSheafData) (blo_104 : (T.subst Y q J []).theta_value_entry_nonvanishing)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) (ideal_sheaf_image_1 ε J) []).theta_value_entry_nonvanishing ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) (ideal_sheaf_image_1 ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have h_loc_13060 : ε = (ker_subscheme_iso_source e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, ker_subscheme_iso_inv_comp]
  subst h_loc_13060
  have h_loc_5035 : AlgebraicGeometry.Smooth q := by
    have h := blo_104.smooth
    rwa [SchemeOverField.subst_structure_morphism] at h
  have h_finite_4 : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := blo_104.membership_eq
    rwa [SchemeOverField.subst_structure_morphism] at h
  have h_loc_6675 : AlgebraicGeometry.QuasiCompact q := by
    have h := blo_104.quasi_compact
    rwa [SchemeOverField.subst_structure_morphism] at h
  have h_loc_23667 : is_admissible_center J := by
    have h := blo_104.sheaf_membership_identity
    rwa [SchemeOverField.subst_ideal] at h
  have hlo_102 : (Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec
      = (ker_subscheme_iso_source e).hom ≫ q := by
    rw [← hq, ← Category.assoc, kernel_subscheme_iso_hom_comp]
  have h_loc_12147 : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) := by
    rw [hlo_102]
    infer_instance
  have h_finite_90 : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) := by
    rw [hlo_102]
    infer_instance
  have h_loc_7671 : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec) := by
    rw [hlo_102]
    infer_instance
  have hnz : is_admissible_center (ideal_sheaf_image_1 (ker_subscheme_iso_source e).inv J) := by
    rw [ideal_image_iso_inv (ker_subscheme_iso_source e) J]
    exact admissible_center_comap_iso (ker_subscheme_iso_source e) J h_loc_23667
  have hdim : scheme_complexity ((Scheme.Hom.ker e).subscheme) = scheme_complexity Y := by
    rw [scheme_complexity_eq, scheme_complexity_eq,
      krull_dim_eq_of_homeomorph (Scheme.homeoOfIso (ker_subscheme_iso_source e))]
  exact ⟨⟨wed_100.charZero, h_finite_90, hnz, wed_100.one_le_mult, h_loc_7671, h_loc_12147,
    ideal_sheaves_nil_of_smooth_1 ((Scheme.Hom.ker e).subschemeι ≫ T.structure_morphism_to_spec)⟩, hdim⟩

end SchemeConstructions_1

end SchemeGeometry_7

end
