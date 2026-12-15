import Mathlib
import R.CompAppTopApply_M28711
import R.ExistsGeometricBoundOfGenerators_M86160
import R.IdealEqTopOfRestrictEqTop_M66343
import R.EtaleCoordinateChart_M97060
import R.CoordinateIdealSpanRestriction_M33473
import R.SpanEqTopOfBasicOpenCover_M69892
import R.MemSupportComapOfMemSupport_M17658
import R.OrderLocusSubsetSupport_M99909
import R.MatrixMeasureMulLe_M80962
import R.ChartCoordinateConditionIff_M88869
import R.StableUnderBaseChangedEndomorphism_M91027
import R.ExistsBoundAfterMatrixMap_M81686
import R.EventuallySiegelFamilyEstimate_M85715
import R.FieldExtensionProjectionSurjective_M30253
import R.SmoothPushforward_M01475
import R.EventuallySiegelFamilyEstimate_M47355
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry_7

theorem field_extension_base_change {k K : Type u} [Field k] [Field K]
    [CharZero k] [CharZero K] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (Spec.map φ))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : ideal_sheaf_order_condition_1 k p A m H) :
    ideal_sheaf_order_condition_1 K (pullback.snd p (Spec.map φ))
      (A.comap (pullback.fst p (Spec.map φ))) m
      (H.comap (pullback.fst p (Spec.map φ))) := by
  intro y
  obtain ⟨U, hU, hxU, h_mem_2233⟩ := h ((pullback.fst p (Spec.map φ)).base y)
  have h_loc_11180 : IsAffineOpen (pullback.fst p (Spec.map φ) ⁻¹ᵁ U) :=
    hU.preimage (pullback.fst p (Spec.map φ))
  refine ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_loc_11180, hxU, ?_⟩
  rcases h_mem_2233 with ⟨hdisj, h_loc_22136⟩ | ⟨n, c, j, hH, parabolic_automorphism_and_mul_inv⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [ideal_sheaf_field_extension p φ A m, Set.disjoint_left]
      intro a ha ha'
      exact Set.disjoint_left.mp hdisj ha ha'
    · have h1 := restrict_comap_ideal (pullback.fst p (Spec.map φ)) H U
      rw [h_loc_22136, Scheme.IdealSheafData.comap_top] at h1
      exact h1
  · right
    refine ⟨n, c.etale_chart_pullback (is_pullback_field_extension p φ), j, ?_, ?_⟩
    · refine coordinate_ideal_span_restriction h_loc_11180
        (c.etale_chart_pullback (is_pullback_field_extension p φ))
        (H.comap (pullback.fst p (Spec.map φ))) {j} ?_
      rw [Scheme.IdealSheafData.comap_ideal_affine H (pullback.fst p (Spec.map φ))
          ⟨U, hU⟩ ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_loc_11180⟩ le_rfl,
        c.ideal_eq_span_coordinates hU H {j} hH, Ideal.map_span]
      simp only [Finset.coe_singleton, Set.image_singleton]
      rw [EtaleCoordinateChart.pullback_coordinate_section]
    · refine (chart_coordinate_condition_iff K (pullback.snd p (Spec.map φ))
        (A.comap (pullback.fst p (Spec.map φ))) m h_loc_11180
        (c.etale_chart_pullback (is_pullback_field_extension p φ)) j).mpr ?_
      rw [ideal_transform_field_extension p φ m A,
        Scheme.IdealSheafData.comap_ideal_affine (ideal_sheaf_transform k p A m)
          (pullback.fst p (Spec.map φ)) ⟨U, hU⟩
          ⟨pullback.fst p (Spec.map φ) ⁻¹ᵁ U, h_loc_11180⟩ le_rfl,
        EtaleCoordinateChart.pullback_coordinate_section]
      exact Ideal.mem_map_of_mem _ ((chart_coordinate_condition_iff k p A m hU c j).mp parabolic_automorphism_and_mul_inv)

namespace SchemeBlowups

private theorem field_base_change_finite_type (k L : Type u) [Field k] [Field L]
    [CharZero k] [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (f : k →+* L)
    [hft : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (spec_map_of_field_hom k L f))]
    (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData)
    (h : ideal_sheaf_order_condition_1 k p A m H) :
    ideal_sheaf_order_condition_1 L (pullback.snd p (spec_map_of_field_hom k L f))
      (A.comap (pullback.fst p (spec_map_of_field_hom k L f))) m
      (H.comap (pullback.fst p (spec_map_of_field_hom k L f))) := by
  revert hft
  rw [spec_map_field_hom_eq k L f]
  intro hft
  exact @field_extension_base_change k L _ _ _ _ X p _ _
    (CommRingCat.ofHom f) hft A m H h

private theorem singleton_boundary_field_extension (k L : Type u) [Field k] [Field L]
    {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : k →+* L)
    (H : X.IdealSheafData) (h_loc_23664 : ideal_sheaves_over_field p [H]) :
    ideal_sheaves_over_field (pullback.snd p (spec_map_of_field_hom k L f))
      [H.comap (pullback.fst p (spec_map_of_field_hom k L f))] := by
  rw [spec_map_field_hom_eq k L f]
  exact boundary_list_pullback p (CommRingCat.ofHom f) [H] h_loc_23664

theorem ideal_base_change_condition : scheme_base_change_condition.{u} := by
  intro S L instL h_arg_8986 f hV hV' H hadm h_loc_23664
  refine ⟨?_, ?_⟩
  · rw [S.base_change_structure_morphism L f, S.base_change_ideal_eq_comap L f, S.base_change_mult L f]
    intro h_finite_134
    exact @field_base_change_finite_type S.base L S.instField instL hV.charZero
      h_arg_8986 S.scheme S.structure_morphism_to_spec hV.smooth hV.membership_eq f h_finite_134 S.ideal S.mult H
      (@hadm hV.membership_eq)
  · rw [S.base_change_structure_morphism L f]
    exact @singleton_boundary_field_extension S.base L S.instField instL S.scheme S.structure_morphism_to_spec
      hV.smooth f H h_loc_23664

end SchemeBlowups

end SchemeGeometry_7

end
