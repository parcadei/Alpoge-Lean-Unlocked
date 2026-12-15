import Mathlib
import R.IsNoetherianOfIdealMorphism_M73586
import R.IdealSheafImageEqKernel_M61719
import R.EtaleCoordinateChart_M97060
import R.MemOrderAtLeastLocus_M29553
import R.FlatBaseChangeCompatible_M04576
import R.BlowupBaseChange_M23305
import R.PlaneInterpolationBound_M40628
import R.OrderLocusSubsetSupport_M99909
import R.NonemptyOrderLocus_M10459
import R.StableUnderBaseChangedEndomorphism_M91027
import R.KrullDimensionLtTop_M30102
import R.AppendObjRight_M78032
import R.IdealMorphismTransport_M92362
import R.SurjectiveOfFiniteLocalIdeals_M69294
import R.IdealSpecializationAxioms_M37858
import R.GapBasisMembership_M80040
import R.CubicSplittingHeightTransfer_M17238
import R.ProjectionLocallyOfFiniteType_M62783
import R.CubicSplittingHeightData_M29989
import R.TerminalBoundaryBound_M96559
import R.EmptyOrderLocusComap_M47902
import R.GapIdealCenterAdmissibility_M35643
import R.ProperCenterCondition_M47130
import R.LocallyNoetherianTowerObj_M62695
import R.ProperCenterBoundaryCompatibility_M89651
import R.SchemeTowerOver_M88987
import R.IdealMorphismTransport_M04054
import R.ExistsNonzeroPolyVanishingOnExceptiona_M19847
import R.SchemeOverField_M99152
import R.StructureMorphismZero_M25883
import R.StableUnderBaseChangedEndomorphism_M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry_7

def scheme_reduction_principle : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    ideal_sheaf_order_condition_1 k p A μ H →
      ideal_sheaf_order_condition_1 k (q ≫ p) (A.comap q) μ (H.comap q)

namespace SchemeMorphism

private theorem pullback_fst_self_property {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem pullback_snd_self_property {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem morphism_property_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem comap_list_comp {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem ideal_heq_congr (hinv : IdealSheafLocusInvariance.{u}) (T : SchemeOverField.{u})
    (rc : (S : SchemeOverField.{u}) → S.dim ≤ T.dim → ℕ → S.UltrafilterSpecialization)
    {S₁ S₂ : SchemeOverField.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc S₁ H₁).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T rc S₂ H₂).boundary_tower_of_maximal.toBlowupSequence_1 := by
  subst hS
  have h_loc_5482 : H₁ = H₂ := eq_of_heq hH
  subst h_loc_5482
  rfl

private theorem specialization_of_smooth_pullback (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (S' : SchemeOverField.{u})
    (hV : S'.theta_value_entry_nonvanishing) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.structure_morphism_to_spec)) :
    ideal_sheaves_over_field (f ≫ S'.structure_morphism_to_spec)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := combine_arithmetic_bounds.scheme_condition_of_normalized_gap S' hV Y (f ≫ S'.structure_morphism_to_spec) f rfl
  have hs : (S'.pullback_scheme_data Y (f ≫ S'.structure_morphism_to_spec) f).structure_morphism_to_spec = f ≫ S'.structure_morphism_to_spec :=
    SchemeOverField.pullback_structure_morphism S' Y (f ≫ S'.structure_morphism_to_spec) f
  have hb : (S'.pullback_scheme_data Y (f ≫ S'.structure_morphism_to_spec) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    SchemeOverField.pullback_boundary_eq_map S' Y (f ≫ S'.structure_morphism_to_spec) f
  have h_loc_23664 := hpb.scheme_compatibility
  rw [hs, hb] at h_loc_23664
  exact h_loc_23664

private theorem monotone_dimension_reduction (h_loc_6437 : ProperCenterCondition.{u})
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (parabolic_automorphism_and_mul_inv : SchemeModification.tower_scheme_resolution_condition.{u}) (h_arg_5828 : SchemeModification.boundary_resolution_condition_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) (h_mem_2400 : S.theta_value_entry_nonvanishing)
    (h_mem_2040 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_le_2251 : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (h_arg_6971 : AlgebraicGeometry.Smooth q) (h_arg_5567 : AlgebraicGeometry.Flat q)
    (h_arg_14010 : AlgebraicGeometry.Surjective q) (h_arg_1190 : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.structure_morphism_to_spec)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.structure_morphism_to_spec)]
    (H' : X'.IdealSheafData)
    (h_loc_13090 : ideal_sheaf_order_condition_1 S.base (q ≫ S.structure_morphism_to_spec) (S.ideal.comap q) S.mult H')
    (h_loc_352 : ideal_sheaves_over_field (q ≫ S.structure_morphism_to_spec) [H']) :
    scheme_data_compatible q
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along S q) H').boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
  have := h_arg_6971
  have := h_arg_5567
  have := h_arg_14010
  have := h_arg_1190
  have h_le_7064 : AlgebraicGeometry.IsNoetherian S.scheme := h_mem_2400.is_noetherian_of_ideal_morphism
  have h_loc_13402 : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (SchemeConstructions.pullback_scheme_with_ideal_along S q).theta_value_entry_nonvanishing :=
    combine_arithmetic_bounds.scheme_condition_of_normalized_gap S h_mem_2400 X' (q ≫ S.structure_morphism_to_spec) q rfl
  have h_le_52 : (SchemeConstructions.pullback_scheme_with_ideal_along S q).dim ≤ T.dim :=
    le_trans (combine_arithmetic_bounds.dimension_le_of_etale X' S.scheme q h_mem_2400.krull_dimension_lt_top) h_le_2251
  refine SchemeModification.specialization_of_downward_closed h_loc_6437 combine_arithmetic_bounds parabolic_automorphism_and_mul_inv h_arg_5828 hinv P hmono A B hspec T h_le_7061
    S h_mem_2400 h_mem_2040 h_le_2251 H hH h_arg_9574 q hV' h_le_52 H' ?_ ?_
  · intro _inst
    exact h_loc_13090
  · exact h_loc_352

private theorem boundary_compatibility_of_antitone (h_loc_6437 : ProperCenterCondition.{u})
    (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u})
    (parabolic_automorphism_and_mul_inv : SchemeModification.tower_scheme_resolution_condition.{u}) (h_arg_5828 : SchemeModification.boundary_resolution_condition_1.{u})
    (hinv : IdealSheafLocusInvariance.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (T : SchemeOverField.{u}) (h_le_7061 : P T.dim)
    (S : SchemeOverField.{u}) (h_mem_2400 : S.theta_value_entry_nonvanishing)
    (h_mem_2040 : ∀ x : ↥S.scheme, ideal_order_at S.ideal x ≤ (S.mult : ℕ∞))
    (h_le_2251 : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (h_arg_4770 : AlgebraicGeometry.Etale g) (h_loc_1134 : AlgebraicGeometry.Smooth g)
    (h_arg_6755 : AlgebraicGeometry.Flat g) (h_arg_11289 : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.structure_morphism_to_spec = g ≫ φ)
    (h_arg_3107 : T.scheme.IdealSheafData) (hgi : S.ideal = h_arg_3107.comap g)
    (h_arg_13060 : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) h_arg_13060)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structure_morphism_to_spec],
      ideal_sheaf_order_condition_1 S.base S.structure_morphism_to_spec S.ideal S.mult H)
    (h_arg_9574 : ideal_sheaves_over_field S.structure_morphism_to_spec [H]) :
    ∃ d : SchemeTowerOver T.scheme,
      scheme_data_compatible g
        (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1
        d.blowup_sequence_of_tower_with_centers := by
  classical
  have := h_mem_2400.charZero
  have := h_mem_2400.smooth
  have := h_mem_2400.membership_eq
  have := h_mem_2400.quasi_compact
  have := h_arg_4770
  have := h_loc_1134
  have := h_arg_6755
  have := h_arg_11289
  have h_le_7064 : AlgebraicGeometry.IsNoetherian S.scheme := h_mem_2400.is_noetherian_of_ideal_morphism
  have h_loc_126 : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have h_loc_13790 : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_loc_508 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.structure_morphism_to_spec = b ≫ S.structure_morphism_to_spec := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have h_loc_3074 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : h_arg_3107.comap (a ≫ g) = h_arg_3107.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have h_loc_24960 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact comap_list_comp a b g hab h_arg_13060
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      SchemeConstructions.pullback_scheme_with_ideal_along S a = SchemeConstructions.pullback_scheme_with_ideal_along S b := by
    intro W a b hab
    simp only [SchemeConstructions.pullback_scheme_with_ideal_along, SchemeOverField.pullback_scheme_data]
    rw [h_loc_508 W a b hab, h_loc_3074 W a b hab, h_loc_24960 W a b hab]
  have h_loc_13361 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    pullback_fst_self_property g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_3993 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    pullback_snd_self_property g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_17979 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    pullback_fst_self_property g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_1518 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    pullback_snd_self_property g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_surj_14 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    pullback_fst_self_property g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_surj_19 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    pullback_snd_self_property g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_19983 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    pullback_fst_self_property g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_16766 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    pullback_snd_self_property g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have h_loc_3705 : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    pullback_fst_self_property g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_le_3344 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    pullback_snd_self_property g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have h_loc_5905 : AlgebraicGeometry.Smooth (pullback.fst g g) := h_loc_17979
  have h_loc_1056 : AlgebraicGeometry.Smooth (pullback.snd g g) := h_loc_1518
  have h_loc_16106 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.structure_morphism_to_spec) :=
    morphism_property_comp (pullback.fst g g) S.structure_morphism_to_spec
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_loc_14799 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.structure_morphism_to_spec) :=
    morphism_property_comp (pullback.snd g g) S.structure_morphism_to_spec
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_finite_86 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.structure_morphism_to_spec) :=
    morphism_property_comp (pullback.fst g g) S.structure_morphism_to_spec
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_finite_12 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.structure_morphism_to_spec) :=
    morphism_property_comp (pullback.snd g g) S.structure_morphism_to_spec
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have h_exists_120 : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have h_loc_4400 : pullback.snd g g ≫ S.structure_morphism_to_spec = pullback.fst g g ≫ S.structure_morphism_to_spec :=
    h_loc_508 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_exists_120
  have h_loc_13933 : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    h_loc_3074 (pullback g g) (pullback.snd g g) (pullback.fst g g) h_exists_120
  have h_loc_15948 : SchemeConstructions.pullback_scheme_with_ideal_along S (pullback.snd g g)
      = SchemeConstructions.pullback_scheme_with_ideal_along S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) h_exists_120
  have h_loc_21803 : ideal_sheaf_order_condition_1 S.base (pullback.fst g g ≫ S.structure_morphism_to_spec)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    h_arg_5828 S.base S.scheme S.structure_morphism_to_spec (pullback g g) (pullback.fst g g) S.ideal S.mult
      h_mem_2400.one_le_mult H hH
  have h_loc_4516 : ideal_sheaf_order_condition_1 S.base (pullback.snd g g ≫ S.structure_morphism_to_spec)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    ideal_data_congr S.base h_loc_4400.symm h_loc_13933.symm rfl h_loc_21803
  have h_le_2148 : (S.with_boundary [H]).theta_value_entry_nonvanishing :=
    { charZero := h_mem_2400.charZero
      membership_eq := h_mem_2400.membership_eq
      sheaf_membership_identity := h_mem_2400.sheaf_membership_identity
      one_le_mult := h_mem_2400.one_le_mult
      quasi_compact := h_mem_2400.quasi_compact
      smooth := h_mem_2400.smooth
      scheme_compatibility := h_arg_9574 }
  have h_loc_8348 : ideal_sheaves_over_field (pullback.fst g g ≫ S.structure_morphism_to_spec) [H.comap (pullback.fst g g)] :=
    specialization_of_smooth_pullback combine_arithmetic_bounds (S.with_boundary [H]) h_le_2148 (pullback.fst g g) h_loc_17979 h_loc_16106
  have h_loc_17956 : ideal_sheaves_over_field (pullback.snd g g ≫ S.structure_morphism_to_spec) [H.comap (pullback.fst g g)] := by
    rw [h_loc_4400]
    exact h_loc_8348
  have hs1 := monotone_dimension_reduction h_loc_6437 combine_arithmetic_bounds parabolic_automorphism_and_mul_inv h_arg_5828 hinv P hmono A B hspec T h_le_7061
    S h_mem_2400 h_mem_2040 h_le_2251 H hH h_arg_9574 (pullback.fst g g) h_loc_17979 h_loc_19983 h_surj_14 h_loc_13361
    (H.comap (pullback.fst g g)) h_loc_21803 h_loc_8348
  have det_eq_weight_two_minor := monotone_dimension_reduction h_loc_6437 combine_arithmetic_bounds parabolic_automorphism_and_mul_inv h_arg_5828 hinv P hmono A B hspec T h_le_7061
    S h_mem_2400 h_mem_2040 h_le_2251 H hH h_arg_9574 (pullback.snd g g) h_loc_1518 h_loc_16766 h_surj_19 h_loc_3993
    (H.comap (pullback.fst g g)) h_loc_4516 h_loc_17956
  have hseq : (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along S (pullback.snd g g))
        (H.comap (pullback.fst g g))).boundary_tower_of_maximal.toBlowupSequence_1
      = (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along S (pullback.fst g g))
        (H.comap (pullback.fst g g))).boundary_tower_of_maximal.toBlowupSequence_1 :=
    eq_of_heq (ideal_heq_congr hinv T (fun S' _ i => A i S') h_loc_15948
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have h_loc_2198 : scheme_data_compatible (pullback.snd g g)
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
        (SchemeConstructions.pullback_scheme_with_ideal_along S (pullback.fst g g))
        (H.comap (pullback.fst g g))).boundary_tower_of_maximal.toBlowupSequence_1
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 := by
    rw [← hseq]
    exact det_eq_weight_two_minor
  have h_loc_779 : scheme_data_compatible (pullback.fst g g)
      ((SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
          S H).boundary_tower_of_maximal.toBlowupSequence_1.flat_pullback (pullback.fst g g))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 :=
    flat_base_change_compatible _ _
  have h_loc_14896 : scheme_data_compatible (pullback.snd g g)
      ((SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
          S H).boundary_tower_of_maximal.toBlowupSequence_1.flat_pullback (pullback.snd g g))
      (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1 :=
    flat_base_change_compatible _ _
  have e1 := h_loc_779.plane_interpolation_bound hs1
  have e2 := h_loc_14896.plane_interpolation_bound h_loc_2198
  obtain ⟨s, hs⟩ := exists_blowup_sequence_descent g
    (SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S') S H).boundary_tower_of_maximal.toBlowupSequence_1
    (e1.trans e2.symm)
  exact ⟨SchemeTowerOver.to_scheme_tower s, hs.scheme_data_of_compatible_sequence (SchemeTowerOver.tower_of_centers_compatible s).symm⟩

theorem boundary_base_change_of_stagewise
    (h_loc_6437 : ProperCenterCondition.{u}) (combine_arithmetic_bounds : SchemeMorphisms.IdealSpecializationAxioms.{u}) (hinv : IdealSheafLocusInvariance.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → scheme_parameter_type.{u}) (B : scheme_parameter_type.{u})
    (hspec : ∀ j : ℕ, BoundaryBaseChangeCompatibility P j (A j) B)
    (parabolic_automorphism_and_mul_inv : SchemeModification.tower_scheme_resolution_condition.{u})
    (h_arg_5828 : SchemeModification.boundary_resolution_condition_1.{u})
    (T : SchemeOverField.{u}) (h : SchemeConstructions_1.CubicSplittingHeightData P T) :
    ∃ d : SchemeTowerOver T.scheme,
      scheme_data_compatible (SchemeAlgebra.normalized_scheme_projection T h.valid)
        (SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)).blowup_sequence_of_tower_with_centers
        d.blowup_sequence_of_tower_with_centers := by
  classical
  obtain ⟨d, hd⟩ :=
    boundary_compatibility_of_antitone h_loc_6437 combine_arithmetic_bounds parabolic_automorphism_and_mul_inv h_arg_5828 hinv P hmono A B hspec
      T h.dimension_condition
      (SchemeAlgebra.scheme_transform T h.valid) (BlowupSequence_2.gap_ideal_center_admissibility h_loc_6437 P T h)
      (BlowupSequence_2.transform_order_le_mult h_loc_6437 P T h)
      (h_loc_6437.transform_dim_le T h.valid)
      (SchemeAlgebra.normalized_scheme_projection T h.valid)
      (SchemeAlgebra.etale_normalized_projection T h.valid)
      (SchemeAlgebra.normalized_projection_smooth T h.valid)
      (SchemeAlgebra.flat_normalized_projection_1 T h.valid)
      (SchemeAlgebra.surjective_of_finite_local_ideals T h.valid (h_loc_6437.normalized_gap_condition_4 T h.valid h.smooth_ideal_reduction))
      T.structure_morphism_to_spec rfl
      (SchemeAlgebra.gap_basis_ideal T h.valid) rfl
      T.boundary rfl
      (SchemeAlgebra.normalized_gap_ideal T h.valid)
      (by
        intro _inst
        exact BlowupSequence_2.gap_basis_membership h_loc_6437 P T h)
      (BlowupSequence_2.normalized_affine_cover_reduction h_loc_6437 P T h)
  have hcs : SchemeAlgebra.transformed_ideal_tower T h.valid hinv (SchemeConstructions_1.specialization_by_dimension A T)
      = SchemeGeometry_1.ideal_sheaf_tower_of_invariance hinv T (fun S' _ i => A i S')
          (SchemeAlgebra.scheme_transform T h.valid)
          (SchemeAlgebra.normalized_gap_ideal T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← IdealSheafTowerWithProjections.maximal_boundary_tower]
  exact hd

end SchemeMorphism

end SchemeGeometry_7

end
